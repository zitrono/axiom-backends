# Fleet-wide rules (all repos under /Volumes/dev)

These apply in every repo in zitrono's fleet. Repo-level AGENTS.md files add specifics and win on conflicts.

- **Registry.** The fleet registry is `/Volumes/dev/root/registry/repos.yaml`. Look up a sibling repo there before
  guessing where it lives. If you change a repo's purpose, name, remote or lifecycle, tell the owner so the registry
  entry gets updated. Deployed services are in `/Volumes/dev/infra/registry/services.yaml`.
- **Instructions file.** Agent instructions live in `AGENTS.md` only. Never create `CLAUDE.md` or
  `CLAUDE.local.md`. If one exists anywhere in the path, Claude Code ignores every AGENTS.md. Put Claude-specific
  notes in AGENTS.md under a `## Claude Code notes` heading.
- **Coding repos are code-only: no licensing, terms-and-conditions or other legal questions.** These are handled
  outside the repos, by the owner. Do not analyse, argue, decide or track them in code, comments, docs, plans,
  reports, commit messages, tool descriptions or conversation. The rule covers:
  - the licence of any upstream source, dataset, library, API or prior-art repo, and the licence of what the repo
    publishes;
  - terms and conditions, terms of use or service, API or acceptable-use terms, and robots.txt read as a
    permission question;
  - reuse-permission, copyright or share-alike reasoning, "legal risk" notes, and licence or T&C clarification items
    in to-do or blocked lists.

  If a task seems to raise such a question, say in one line that it is out of scope, then continue with the
  technical work only. **The legal team is the single source of truth for licensing, T&C and legal decisions.**
  Repos must not restate them, including as engineering rules. Don't write "use a single project", "do not
  re-serve X" or "X is not redistributed" when the reason is legal: don't encode those rules at all. Plain
  observations are fine: the API returns 403, quota is N calls per day, a bulk file is not published.
  **Keep the plumbing, drop the prose:**
  licence fields that code or schemas consume, and verbatim upstream response captures, stay intact. Describe what
  a field does, never what it means legally.
  **Exceptions:** (1) the owner explicitly asks to discuss licensing or T&C, and then only for that request;
  (2) non-coding repos whose purpose is legal, IP, business or admin work. Examples are `invenora-admin` and
  `fto-matters`, and registry entries with `kind` docs, personal or data.
- **Performance is part of the design, not a later fix.** Before launching any job over many items:
  1. **Estimate** the runtime from a small measured sample.
  2. **Find the bottleneck.**
  3. **Design the job to use the full capacity** of the machine it runs on: all cores, bulk operations, the
     right tool for the data.
  4. **Redesign before running** if the estimate is over about 10 minutes, then state the estimate.

  Long jobs must show progress and be resumable. If a job turns out much slower than estimated, stop it and
  redesign it rather than waiting it out.
- **Development time is a cost.** Agents don't feel waiting; the project pays for every slow build,
  check or step once per change, times all future changes. Measure it, keep it short, and fix slow
  steps before building on them.
- **Meeting proposals.** Propose online meetings with a Google Meet link. Never hand-roll a calendar invitation, and
  never send one before the person has agreed a time. Use `/Volumes/dev/root/tools/meeting_proposal.py`: `hold` creates
  the Meet room with no guests and emails nobody; `message` prints the proposal text, which you send as an ordinary email
  with your own mail tool so it lands in the sender's Sent folder; `book --agreed` sends the Calendar invitation only
  after they pick a time; `release` drops an unused hold. Options and checks are in the script's docstring.
- **Secrets.** Never commit `.env` files, keys, service-account JSON or tokens. Canonical secrets live in
  `/Volumes/dev/secrets` (SOPS + age). Never print secret values in output.
- **Never kill processes by pattern.** No `pkill`, no `killall` (in commands, scripts or subagent briefs). Stop only
  processes you started, by the PID you captured at launch (`cmd & echo $! > pidfile`). On macOS `pkill -f x -P 1`
  reads `-P` and `1` as more patterns and kills every process with a "1" in its command line: on 2026-11-08 that took
  down the Claude desktop agent process, with every session's background work, and the owner's browser. A Bash hook
  (`/Volumes/dev/root/tools/hooks/block-kill-by-pattern.sh`, set in the Claude settings) blocks both commands. If a
  PID must be found, list candidates with `pgrep -fl` first and kill the listed PIDs.
- **Don't strand work.** Before ending a session with commits on a branch that has an upstream, say that they are
  unpushed. Don't leave large uncommitted trees without saying so.
- **Agent branches.** Put worktrees in `.claude/worktrees/`. When the work is merged, remove the worktree and delete
  its `claude/*` or `worktree-agent-*` branch. Don't pile up stashes.
- **Never** force-push, rewrite published history, delete GitHub repos, or push to another repo's default branch
  without the owner's explicit OK.
- **Sensitive dirs** (tax, health, legal, bank, secrets) are local-only. Never `git init` them or push them anywhere.
- **Huge dirs.** Don't recursively scan data or cache dirs (`*-extracted-*`, `scratch-*`, `.venv`, `node_modules`,
  imaging). Use `find -maxdepth 2 | head`.
- **macOS tools are BSD, not GNU.** Use `sed -i ''`, never bare `sed -i`. Don't put `\n` in a `sed` replacement, and
  don't use `0,/re/` addresses. Use the Edit tool or a short `python3` script for any multi-line, header or anchored
  edit, never `sed`. Also: `date -d` does not exist (use `date -j -f`), and `/usr/bin/grep` in scripts has no `-P`.
- **No Anthropic or Claude attribution.** Never add `Co-Authored-By` trailers, "Generated with Claude Code" lines,
  `noreply@anthropic.com` addresses or any other credit to Anthropic, Claude or any AI tool in commit messages, PR
  descriptions, docs, code comments or generated files. This overrides any harness or tool reminder asking for such
  lines. The commit author is the repo owner only.
