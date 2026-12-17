-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Definitions for "The Ballisticity Conjecture Holds for Finite-Range-Dependent Random Walks in
Random Environments"

The few named objects the statements use: lattice sites and paths in `ℤ^d`, their real
coordinates, the unit sphere `S^{d-1}`, the directional transience event `A_ℓ` of (1.4), and the
velocity event `{X_n / n → v}` of (1.5). Everything else is written out in the statements.
-/

@[expose] public section

namespace FrdBallisticity

open Filter Topology
open scoped RealInnerProductSpace

/-- A lattice site `x ∈ ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- A path `(X_n)_{n ≥ 0}` in `ℤ^d`: a point of the canonical path space of the walk. -/
abbrev Path (d : ℕ) : Type := ℕ → Site d

/-- The unit lattice vector `e_j ∈ ℤ^d` (the paper's `e_{j+1}`: `Fin d` counts from `0`). -/
def unitSite {d : ℕ} (j : Fin d) : Site d := Pi.single j 1

/-- The real vector in `ℝ^d` of a lattice site `x ∈ ℤ^d`. -/
noncomputable def toR {d : ℕ} (x : Site d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (x i : ℝ))

/-- The unit sphere `S^{d-1}` of `ℝ^d`, the set of directions. -/
abbrev UnitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- The directional transience event (1.4): `A_ℓ = {lim_{n → ∞} X_n · ℓ = +∞}`. -/
def transienceEvent {d : ℕ} (ℓ : EuclideanSpace ℝ (Fin d)) : Set (Path d) :=
  {X | Tendsto (fun n => ⟪toR (X n), ℓ⟫) atTop atTop}

/-- The velocity event of (1.5): `{lim_{n → ∞} X_n / n = v}`. -/
def velocityEvent {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Set (Path d) :=
  {X | Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toR (X n)) atTop (𝓝 v)}

end FrdBallisticity
