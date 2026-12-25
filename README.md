# MiRCorridor: Machine-Checked Minimal L- and S-Corridor Widths for Bounded-Curvature Rectangular Mobile Robots in Lean 4

- **Author:** Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark (`ORCID: 0009-0001-5943-3957`)
- **Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **License:** MIT (`LICENSE`)
- **Trust Profile:** `0` `sorry` in `Solution` and `MiRCorridor/`, `0` `native_decide`, `0` `Float`, standard axioms `[propext, Quot.sound, Classical.choice]` only, verified across Lean `v4.36.0`, `leanchecker --fresh`, `nanoda_bin`, `con-ron --verified`, and `lake comparator`.

> **Geometric Model & Safety Notice:** Every theorem in this repository certifies bare-body geometric properties of an idealized closed $l \times w$ centered rectangle moving forward at unit speed with $1/R$-Lipschitz clockwise heading and zero wall clearance. The turning radius $R$ is strictly a free model parameter, **not** a Mobile Industrial Robots (MiR) hardware specification—differential-drive MiR250, MiR600, and MiR1350 robots can pivot in place ($R = 0$). These bare-body minima are **not** operating, safety, or ISO 3691-4 layout recommendations.

---

## 1. Mathematical Model and Scope

A planar robot is modeled as a closed rectangle of length $l$ and width $w$ centered at $(x(t), y(t))$ with clockwise heading $\theta(t)$:

- **`ForwardPath R x y θ`:** $x'(t) = \cos\theta(t)$, $y'(t) = -\sin\theta(t)$, and $|\theta(s) - \theta(t)| \le |s - t|/R$ for all $s, t \in \mathbb{R}$. Because $\theta$ is only required to be $1/R$-Lipschitz, straight segments and circular arcs of radius $R$ may be joined directly without $C^2$ curvature smoothing.
- **L-corridor (`LRegion c`, `LTurn`, `LFeasible`):** Equal-width orthogonal corridor legs of width $c$ meeting at the inner corner $(0, 0)$. Forward traversals start in the horizontal leg ($Y \ge 0$) with exact heading $\theta(a) = 0$ and end in the vertical leg ($X \ge 0$) with heading $\pi/2 + 2\pi k$ for arbitrary integer winding $k \in \mathbb{Z}$.
- **S-corridor (`SRegion c D`, `STurnAll`, `SFeasibleAll`):** Equal-width incoming and outgoing horizontal legs separated by a vertical aisle of width $c$ and centreline jog $D$. Unrestricted forward traversals start before the vertical aisle with exact heading $\theta(a) = 0$ and exit past it with heading $2\pi k$ for any $k \in \mathbb{Z}$, with **no** intermediate heading restriction.

Let $\rho = \sqrt{(R + w/2)^2 + (l/2)^2}$, $r = R - w/2$, and

$$c^*(l, w, R) = \rho - \frac{R - w/2}{\sqrt{2}}.$$

---

## 2. Exported Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

All eleven flagship declarations are stated in Mathlib-only [`Challenge.lean`](Challenge.lean) and proved in [`Solution.lean`](Solution.lean) (re-exporting the 12-module `MiRCorridor` library):

| # | Declaration (`MiRCorridors.*`) | Certified Statement |
| --- | --- | --- |
| 1 | `lturn_isLeast` | For $l, w > 0$, $R \ge w/2$, $R \ge (l-w)/2$, and $c^* \le (l+w)/\sqrt{2}$, $c^*$ is the exact least feasible L-corridor width over all forward $1/R$-Lipschitz paths (arbitrary integer winding). |
| 2 | `reverse_winding` | Any forward motion in `LRegion c` turning from $\theta(a) \ge 0$ to $\theta(b) \le -\pi/2$ requires $c \ge R + (l+w)/2$. |
| 3 | `cStar_lt_reverse` | Whenever $l, w > 0$ and $R \ge w/2$, $c^*(l, w, R) < R + (l+w)/2$. |
| 4 | `STurnAll.window` | Whenever $l, w \ge 0$, $R > 0$, and $c < \mathrm{windowWidth}(l, w, R)$, every unrestricted S-corridor traversal stays strictly inside $(-\pi/4, 3\pi/4)$ and finishes with $\theta(b) = 0$ ($k = 0$). |
| 5 | `sturn_impossible_all` | Over all unrestricted forward traversals `STurnAll`, if the two turning-centre discs strictly overlap ($(c + 2r\sin\alpha)^2 + (c - D + 2r\cos\alpha)^2 < (2R)^2$) under the explicit geometric side conditions, no traversal exists. |
| 6 | `sturn_isLeast_all` | Under the 16 explicit pre-peak interaction hypotheses, including the circle-tangency equation $(c + 2r\sin\alpha)^2 + (c - D + 2r\cos\alpha)^2 = (2R)^2$, $c$ is the exact least feasible S-corridor width in `SFeasibleAll`. |
| 7 | `strict_penalty` | Whenever $R > w/2$, $\pi/4 < \alpha \le \pi/2$, and $\rho - c = (R - w/2)\cos\alpha$, we have $c^*(l, w, R) < c$. |
| 8 | `mir_lturn_certified_brackets` | Seven certified `IsLeast` and rational interval brackets (in mm) for MiR250 ($800 \times 580$ mm at $R = 290, 600, 1000$ mm) and MiR600/MiR1350 ($1350 \times 910$ mm at $R = 455, 600, 1000, 1500$ mm). |
| 9 | `sjog_mir250_R1000_D1700_all` | For $800 \times 580$ mm, $R = 1000$ mm, $D = 1700$ mm, no `STurnAll` traversal exists for $c \le 900.01$ mm, `900.03` mm is feasible, and $c^* < 848.55$ mm ($> 51.4$ mm strict interaction penalty). |
| 10 | `sjog_mir600_mir1350_R1500_D2400_all` | For $1350 \times 910$ mm, $R = 1500$ mm, $D = 2400$ mm, no `STurnAll` traversal exists for $c \le 1389.97$ mm, `1389.99` mm is feasible, and $c^* < 1329.33$ mm ($> 60.6$ mm strict interaction penalty). |
| 11 | `sturn_isLeast_all_instance` | Concrete non-vacuity witness: for $800 \times 580$ mm at $R = 1000$ mm, $\exists\, c \in (899.95, 899.97)$ mm and $D \in (1696, 1698)$ mm with $c^* < c$ and `IsLeast {c | SFeasibleAll 800 580 1000 c D} c`. |

### Certified Numerical Summary (Bare-Body Geometric Minima, mm)

| Nominal Footprint | $R$ (mm) | L-Corridor $c^*$ Bracket (mm) | S-Corridor Instance ($D$, mm) | No Traversal $\le$ (mm) | Feasible At (mm) | Certified Penalty Over $c^*$ |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| MiR250 ($800 \times 580$) | 290 | `(704.556, 704.558)` | — | — | — | — |
| MiR250 ($800 \times 580$) | 600 | `(756.552, 756.554)` | — | — | — | — |
| MiR250 ($800 \times 580$) | 1000 | `(848.546, 848.548)` | 1700 | `900.01` | `900.03` | **`> 51.4 mm`** |
| MiR600 / MiR1350 ($1350 \times 910$) | 455 | `(1133.015, 1133.017)` | — | — | — | — |
| MiR600 / MiR1350 ($1350 \times 910$) | 600 | `(1149.927, 1149.929)` | — | — | — | — |
| MiR600 / MiR1350 ($1350 \times 910$) | 1000 | `(1218.574, 1218.576)` | — | — | — | — |
| MiR600 / MiR1350 ($1350 \times 910$) | 1500 | `(1329.321, 1329.323)` | 2400 | `1389.97` | `1389.99` | **`> 60.6 mm`** |

---

## 3. Explicit Coverage Boundaries and Limitations

- **Start heading:** `LTurn` and `STurnAll` fix $\theta(a) = 0$ exactly (internal `lturn_core` assumes only $\theta(a) \le 0$).
- **S-corridor pre-peak regime:** `sturn_isLeast_all` proves exact minimality only where all 16 explicit hypotheses (`hw` through `hwin`, including `htop` and the tangency equation `hcirc`, with $r + l/2 \le D < 2\rho - c$) hold simultaneously. It does **not** cover every jog in that range or every jog with a penalty. Floating-point boundary scans (not Lean proofs) indicate:
  - Even within $r + l/2 \le D < 2\rho - c$, no $\alpha \in [\pi/4, \pi/2]$ solves the tangency equation on $D \in [710, 1085.08)$ mm (MiR250, $R = 600$ mm), $D \in [1220, 1782.92)$ mm (MiR600/MiR1350, $R = 1000$ mm), and $D \in [1720, 1748.98)$ mm (MiR600/MiR1350, $R = 1500$ mm), so `sturn_isLeast_all` gives no minimum there.
  - For MiR250 at $R = 1000$ mm, `hD` omits $D \in [1099.2, 1110)$ mm (where Lean gives the lower bound only).
  - For MiR250 from about $R = 1384.3$ mm upward, the `hD` and `hc` intervals no longer overlap before the peak (`hc` fails across the whole pre-peak window from about $R = 1489.8$ mm), so `sturn_isLeast_all` yields no exact minimum there.
  - At the peak equality $D = 2\rho - c$, `MiRCorridor/SUpper.lean` proves feasibility under its remaining hypotheses while `sturn_isLeast_all` requires strict positivity `hWy`.
  - Beyond the peak ($D > 2\rho - c$) and for sufficiently short jogs (where required widths can drop below $c^*$), no exact minimum is proved in Lean.

---

## 4. Prior Art and Transparent Disclosure of Unread Sources

**No mathematical priority claim is made on the $c^*$ formula or on general corridor optimality.**

- **Hogan & Book (May 1997)** (*Minimum Aisle Width Path Planning for AGVs*, Georgia Tech SMARTech `hdl:1853/39333`, read in full via OCR text) study the equal-width L-corridor minimum-width problem, identify the $\pi/4$ critical inner-corner orientation (the same critical pose used by our L-corridor lower bound), name straight-line-and-circular-arc (SLCA) paths without presenting their formula, note that a formal proof of global minimality had not been completely developed, and list closed forms, global-minimum proofs, and successive turns as future work.
- **Unread access-restricted dissertation:** Hogan (August 1997, *Minimum Aisle Width Path Planning for Nonholonomic Mobile Robots in Industrial Environments*, PhD dissertation, Georgia Institute of Technology, `hdl:1853/16716`) is restricted to authorized Georgia Tech users and was **not read**. It may contain the $c^*$ closed-form formula itself or related L-/S-corridor results.
- **Unread paywalled 1988 papers:** Wilfong (ICRA 1988, `doi:10.1109/ROBOT.1988.12106`), Tournassoud & Jehl (ICRA 1988, `doi:10.1109/ROBOT.1988.12324`), and Alexander & Maddocks (SIAM J. Appl. Math. 48(1), 1988, `doi:10.1137/0148003`) were **not read** and are cited via Hogan & Book (May 1997) and public abstracts.
- **Companion prior work:** Our earlier UR5e/MiR release (`PALOMAR-2026-12-23-000075`, Zenodo `doi:10.5281/zenodo.25553645`, `joangorting/ainders-sound-ciris-ur5e-palomar`) contains an unexported auxiliary module `SoundCIRIS/MiR.lean` bounding sideways drift of a *disk* in a *straight* aisle; the present repository treats rectangular bodies in L- and S-corridors independently.

---

## 5. Repository Structure and Independent Replay

| File | Role |
| --- | --- |
| `Challenge.lean` | Mathlib-only textbook definitions and 11 theorem statements (`sorry` stubs for Comparator) |
| `Solution.lean` | Public proof export for all 11 theorems (re-exporting `MiRCorridor` + brackets & non-vacuity) |
| `MiRCorridor.lean`, `MiRCorridor/*.lean` | 12-module pure Lean `v4.36.0` proof library (`Defs`, `Progress`, `Corner`, `LTurnLower`, `LTurnUpper`, `TheoremA`, `SCorridor`, `SUpper`, `Window`, `MiR`, `MiRAll`) |
| `comparator.json` | Palomar / Lean Comparator configuration (11 theorems, 3 standard axioms, `enable_nanoda: true`) |
| `formalization.yaml` | Schema `v0.4` formalization metadata, sources, scope, and verification record |
| `CITATION.cff`, `LICENSE`, `SHA256SUMS.txt` | Citation metadata, MIT license, and file integrity manifest |

### Reproducing Verification Locally (Lean `v4.36.0`)

```bash
# 1. Verify file integrity
shasum -a 256 -c SHA256SUMS.txt

# 2. Fetch Mathlib v4.36.0 cache and build with warnings as errors
lake exe cache get
lake --wfail build Solution

# 3. Check all 11 exported theorems with leanchecker
lake env leanchecker --fresh -v Solution

# 4. Export all 11 theorems and check with independent kernels (nanoda_bin and con-ron)
lake env leanexport Solution -- \
  MiRCorridors.lturn_isLeast MiRCorridors.reverse_winding MiRCorridors.cStar_lt_reverse \
  MiRCorridors.STurnAll.window MiRCorridors.sturn_impossible_all MiRCorridors.sturn_isLeast_all \
  MiRCorridors.strict_penalty MiRCorridors.mir_lturn_certified_brackets \
  MiRCorridors.sjog_mir250_R1000_D1700_all MiRCorridors.sjog_mir600_mir1350_R1500_D2400_all \
  MiRCorridors.sturn_isLeast_all_instance > /tmp/solution.ndjson
con-ron --verified --jobs=2 /tmp/solution.ndjson
# nanoda_bin /tmp/nanoda.json (with export_file_path="/tmp/solution.ndjson", permitted_axioms=["propext","Classical.choice","Quot.sound"])

# 5. Run Lake Comparator (with bubblewrap on Linux, or --inadvisably-no-sandbox locally on macOS)
lake comparator --config comparator.json
```

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
