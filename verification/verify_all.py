"""Replay all nine verification scripts in separate standard-library interpreters."""
from pathlib import Path
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
SCRIPTS = (
    "forest_cubics.py",
    "stars_polynomials.py",
    "stars_C1.py",
    "stars_MS.py",
    "verify_ranks.py",
    "verify_pair.py",
    "verify_changes.py",
    "spectrum_factors.py",
    "spectrum_boxes.py",
)


def main():
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python -B verification/verify_all.py")
    if not __debug__:
        raise SystemExit("Assertions are required. Disable -O, -OO and PYTHONOPTIMIZE.")
    if sys.version_info < (3, 10):
        raise SystemExit("Python 3.10 or later is required.")

    print(f"Python {sys.version.split()[0]} | {len(SCRIPTS)} independent checks", flush=True)
    results = []
    start = time.perf_counter()
    for i, script in enumerate(SCRIPTS, 1):
        print(f"\n[{i}/{len(SCRIPTS)}] {script}", flush=True)
        before = time.perf_counter()
        # Isolate each check from user packages, site initialization and PYTHONPATH.
        try:
            process = subprocess.run(
                [sys.executable, "-B", "-I", "-S", str(HERE / script)], check=False
            )
            status = process.returncode
        except OSError as error:
            print(f"Could not start {script}: {error}", file=sys.stderr, flush=True)
            status = None
        elapsed = time.perf_counter() - before
        results.append((script, status, elapsed))

    total = time.perf_counter() - start
    passed = sum(status == 0 for _, status, _ in results)
    print(f"\n{'Script':<24} {'Result':<7} {'Exit':>6} {'Seconds':>10}")
    print("-" * 50)
    for script, status, elapsed in results:
        result = "PASS" if status == 0 else "FAIL"
        code = str(status) if status is not None else "N/A"
        print(f"{script:<24} {result:<7} {code:>6} {elapsed:>10.3f}")
    print(f"{passed}/{len(SCRIPTS)} passed in {total:.3f} seconds")
    return 0 if passed == len(SCRIPTS) else 1


if __name__ == "__main__":
    sys.exit(main())
