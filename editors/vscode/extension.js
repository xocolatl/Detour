'use strict';

// Starts the Detour language server for .detour files. All highlighting comes from the server's
// semantic tokens; the extension has no grammar of its own.

const fs = require('fs');
const path = require('path');
const vscode = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');

const SERVER = 'detour-language-server' + (process.platform === 'win32' ? '.exe' : '');

let client;

/*
 * Finds the server to run: the `detour.server.path` setting if there is one, then the debug
 * build in this repository (which exists when the extension runs from its source folder, as it
 * does under F5), and finally whatever is on the PATH.
 */
function serverCommand(context) {
  const configured = vscode.workspace.getConfiguration('detour').get('server.path');
  if (configured) {
    return configured;
  }

  const debugBuild = path.join(context.extensionPath, '..', '..', 'compiler', 'target', 'debug', SERVER);

  return fs.existsSync(debugBuild) ? debugBuild : SERVER;
}

async function activate(context) {
  client = new LanguageClient(
    'detour',
    'Detour',
    { command: serverCommand(context) },
    { documentSelector: [{ language: 'detour' }] },
  );
  await client.start();
}

function deactivate() {
  return client ? client.stop() : undefined;
}

module.exports = { activate, deactivate };
