# Prerequisites for Formal Math / Lean 4 (LEMMA)

**Verdict:** `MISSING`  
**Installed by auditor:** Nothing (read-only audit outside install mode).

## 1. Missing Request Inputs (User-Provided)

The LEMMA execution path requires explicit run inputs. Based on the current request (which specified working directory `/home/mariogmarq/Documentos/fedig_lean` and paper source `/home/mariogmarq/Documentos/papers/dg_fl_arxiv/templateArxiv.tex`), the following inputs are missing:

- **`folder`**: Missing (`no text in its file`). A dedicated, writable run folder (new, empty, or continuing a matching earlier run) must be provided; the project working directory or problem file's folder does not count.
- **`problem`**: Missing (`no text in its file`). A readable `.lean` problem file must be provided.
- **`root`**: Missing (`the theorem needs a plain name ([A-Za-z_][A-Za-z0-9_]*); ask the user to rename it`). The target theorem name as declared in the problem file must be provided.

## 2. Missing Tools (`leap-tools` package)

The following required commands were not found on `PATH`:

- `leap`
- `state_manager_bin`
- `lean_verifier_tool_bin`
- `lean_search_tool_bin`

(GNU `timeout`, `git`, `uv`, and `python3` 3.14 are present on this machine.)

### How to Install `leap-tools`

If an older `leap-cli` package is installed (it provides the same `leap` package and commands), uninstall it first:

```bash
uv tool uninstall leap-cli; pipx uninstall leap-cli; python3 -m pip uninstall -y leap-cli
```

Then install the pinned `leap-tools` package using `uv`:

```bash
uv tool install "git+https://github.com/billkunghappy/LEAP-CLI@f81ebec994884aba7dd78f903e403e3716b3787c#subdirectory=packaging/leap-tools"
```

### If Installation Fails

Common causes and fixes:
- GitHub or the pinned commit `f81ebec994884aba7dd78f903e403e3716b3787c` is unreachable, or `git` is unavailable.
- Python < 3.10 or `pip` refusing an `externally-managed-environment` (use `uv` above).
- The installer's bin directory (`uv tool dir --bin`, `pipx environment --value PIPX_BIN_DIR`, or `bin` under `python3 -m site --user-base`) is not on `PATH` — run `uv tool update-shell` (or `pipx ensurepath`) and open a new shell.

## 3. Lean Backend Setup (Required After `leap-tools` Is Installed)

`leap-tools` does not set up Lean automatically. After installing `leap-tools`, configure one of the following Lean backends:

- **Managed local Lean + Mathlib (default):**
  ```bash
  leap lean --no-global
  ```
  Installs Lean `v4.34.0` and a matching Mathlib under `~/.leap/leap_lean` (about 11 GB, 10–20 minutes); `--no-global` leaves the default Lean toolchain alone (omit `--no-global` to also set the global default).
- **Existing Lake project:**
  ```bash
  leap lean --project DIR
  ```
  Reuses a Lake project on Mathlib `v4.34.0` whose default targets build.
- **Remote Kimina server:**
  ```bash
  leap lean --kimina URL
  ```
  Uses a running `kimina-lean-server` while it answers, and falls back to local Lean otherwise.
