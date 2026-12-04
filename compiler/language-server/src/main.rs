use std::error::Error;

use lsp_server::Connection;

fn main() -> Result<(), Box<dyn Error + Send + Sync>> {
    let (connection, io_threads) = Connection::stdio();
    detour_language_server::run(&connection)?;
    // The writer thread finishes only once every sender is gone.
    drop(connection);
    io_threads.join()?;
    Ok(())
}
