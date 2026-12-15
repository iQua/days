// Capture the source revision at build time. The working directory at run
// time may be a different repository, or have no Git checkout at all.
fn git(args: &[&str]) -> Option<String> {
    let output = std::process::Command::new("git").args(args).output().ok()?;
    output
        .status
        .success()
        .then(|| String::from_utf8_lossy(&output.stdout).trim().to_owned())
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    if !std::path::Path::new(".git").exists() {
        return;
    }
    if let Some(revision) = git(&["rev-parse", "--verify", "HEAD"]) {
        println!("cargo:rustc-env=DAYS_GIT_REVISION={revision}");
        // Worktrees have a private HEAD and a shared branch reference.
        for name in [
            Some("HEAD".to_owned()),
            git(&["symbolic-ref", "-q", "HEAD"]),
        ]
        .into_iter()
        .flatten()
        {
            if let Some(path) = git(&["rev-parse", "--git-path", &name]) {
                println!("cargo:rerun-if-changed={path}");
            }
        }
    }
}
