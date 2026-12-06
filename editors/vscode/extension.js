'use strict';

// Starts the Detour language server for .detour files, and restarts it whenever it is rebuilt. All
// highlighting comes from the server's semantic tokens; the extension has no grammar of its own.

const fs = require('fs');
const path = require('path');
const vscode = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');

const SERVER = 'detour-language-server' + (process.platform === 'win32' ? '.exe' : '');

let client;

/*
 * Finds the server to run: the `detour.server.path` setting if there is one, then the debug
 * build in this repository (which exists when the extension runs from its source folder, as it
 * does under F5, or from a link to that folder in the extensions directory), and finally
 * whatever is on the PATH. The extension's path is resolved first, since through a link it is
 * the link's, from which the repository can't be found.
 */
function serverCommand(context) {
  const configured = vscode.workspace.getConfiguration('detour').get('server.path');
  if (configured) {
    return configured;
  }

  const source = fs.realpathSync(context.extensionPath);
  const debugBuild = path.join(source, '..', '..', 'compiler', 'target', 'debug', SERVER);

  return fs.existsSync(debugBuild) ? debugBuild : SERVER;
}

/*
 * Restarts the server whenever its executable changes, as it does each time the compiler is
 * built, so that the editor never goes on running an old one. Cargo replaces the file rather
 * than writing into it, so it is the directory that is watched, and a burst of changes restarts
 * the server once. A server found on the PATH isn't watched.
 */
function restartOnRebuild(context, command) {
  if (!path.isAbsolute(command) || !fs.existsSync(command)) {
    return;
  }

  let pending;
  const watcher = fs.watch(path.dirname(command), (_event, file) => {
    if (file !== path.basename(command)) {
      return;
    }
    clearTimeout(pending);
    pending = setTimeout(() => {
      if (client && fs.existsSync(command)) {
        client.restart().catch((error) => {
          client.error('Restarting the Detour language server failed', error, false);
        });
      }
    }, 1000);
  });
  context.subscriptions.push({
    dispose: () => {
      clearTimeout(pending);
      watcher.close();
    },
  });
}

async function activate(context) {
  const command = serverCommand(context);
  client = new LanguageClient(
    'detour',
    'Detour',
    { command },
    { documentSelector: [{ language: 'detour' }] },
  );
  await client.start();
  restartOnRebuild(context, command);
}

function deactivate() {
  return client ? client.stop() : undefined;
}

module.exports = { activate, deactivate };
