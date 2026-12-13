use std::{env, io, path::Path, process::Command};

fn main() {
    // Document commands select the same two reasoners as Protégé. With no
    // arguments keep the original normalized EL/S4 protocol on stdin.
    let mut args = env::args_os().skip(1).peekable();
    if args.peek().is_some() {
        let launcher = Path::new(env!("CARGO_MANIFEST_DIR")).join("modalowl");
        match Command::new("python3").arg(launcher).args(args).status() {
            Ok(status) => std::process::exit(status.code().unwrap_or(1)),
            Err(error) => {
                eprintln!("modalowl: failed to start the OWL document launcher: {error}");
                std::process::exit(1);
            }
        }
    }
    if let Err(error) = modalowl::protocol::run(io::stdin().lock(), io::stdout().lock()) {
        eprintln!("modalowl: {error}");
        std::process::exit(2);
    }
}
