import IGBlueprint.Lib.N11_4ShgEnv
import IGBlueprint.Lib.N11_4SgdTop

/-! # Node 11.4, the rule of a walk: the path up to the first gate

`Head`: the path `u.2.join u.1` of an environment is simple, in the window of the first end, and ends at its first point of the second gate there. `head_box`,
`head_free`: this holds for the environments of `envS`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref Env see)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd Under)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {n : ℕ} {B Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph}
  {y : Env} {Y : Curve} {u : Curve × Curve}

/-- The path up to the first gate. -/
structure Head (Φ : Strand A) (Y : Curve) (u : Curve × Curve) : Prop where
  simple : (u.2.join u.1).Simple
  link : u.2.finish = u.1.start
  fin : (u.2.join u.1).finish = u.1.finish
  dep : Φ.Dep Y (u.2.join u.1)
  front : Φ.front (u.2.join u.1) = u
  path : Φ.path (u.2.join u.1) = u.2.join u.1
  at_w : (u.2.join u.1).run 1 ∈ Φ.W Φ.a
  off_w : ∀ s ∈ I, s < 1 → (u.2.join u.1).run s ∉ Φ.W Φ.a
  near : (u.2.join u.1).trace ⊆ wnd Φ Φ.a

/-- The first gate is met for the first time at the end of the path. -/
theorem off_path (G₀ : Geo Φ) {c : Curve} (hs : c.Simple) (hp : Φ.path c = c) : ∀ s ∈ I, s < 1 → c.run s ∉ Φ.W Φ.a := by
  intro s hs' hlt hz
  have cr := N11_3Fin.run_cont c
  obtain ⟨x, hx, h1, -, h3⟩ := seg_through cr I0 I1 (G₀.W_closed Φ.a)
  rw [← seg_run c, sub_zero, one_mul, zero_add] at h3
  have h4 : c = seg c.run 0 x := hp.symm.trans h3
  have h5 : c.run 1 = c.run x := (congrArg Curve.finish h4).trans (seg_ends cr I0 hx).2
  have h6 : (1 : ℝ) = x := hs I1 hx h5
  have h7 := h1 s hs' (h6 ▸ hlt)
  rw [sub_zero, one_mul, zero_add] at h7
  exact h7 hz

/-- The path of a state is in the half plane. -/
theorem under_half (T : N11_4Sch.Site Φ Dm) {x : Curve} {v : Wall} {ψ : SphereMap} (hx : Middle x) (b : BedOf Φ x Y v ψ) {P : Curve} {c : Cursor}
    {z' b' : Curve} {d : ChordData} (h : Under (sd Φ) v ψ (frs Φ) P c z' b' d) : P.trace ⊆ closure half := by
  have L := lane_of hx b
  obtain ⟨Q, ζ, h1, rfl, -⟩ := N11_4Sgd.under_rest (Φ := frs Φ) T.hk b.valid b.cht h
  have W := (N11_4Sgd.rest_walk h1).1
  rw [N19_2.trace_map_eq W.sub L.chart.2]
  have h2 : ψ '' closure half ⊆ closure (ψ '' half) := L.chart.2.image_closure
  exact (image_mono W.sub).trans (h2.trans (closure_mono L.sub))

theorem head_box (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hy : y ∈ envS Φ G w φ) (hb : N11_4Sde.Boxed Φ.i Φ.a Φ.u) :
    Head Φ (resY Φ.i y.1) y.2 := by
  have gy : y.1 ∈ goodV Φ G := hy.1
  obtain ⟨-, z, L⟩ := hy.2.1 hb
  have W := L.way
  obtain ⟨σ, τ, H⟩ := N11_4Ssa.cut_front T.geo W.front
  have e1 : (y.2.2.join y.2.1).finish = y.2.1.finish := H.fin'.trans H.fin.symm
  have e2 : way y.2 (Curve.const y.2.1.finish) = y.2.2.join y.2.1 := by
    unfold way; rw [← e1]; exact N8_4Fin.join_const _
  have hP : Φ.path (y.2.2.join y.2.1) = y.2.2.join y.2.1 := by
    have := H.path.trans H.head.symm
    rwa [show way (y, Curve.const y.2.1.finish).1.2 (y, Curve.const y.2.1.finish).2 = y.2.2.join y.2.1 from e2] at this
  have hh : (y.2.2.join y.2.1).trace ⊆ closure half := by
    rcases L.mode with ⟨-, -, -, c, z', b, U⟩ | ⟨-, hn, -⟩
    · have := under_half T gy.1.1 (X.bed _ gy).1.bed U
      rwa [show way (y, Curve.const y.2.1.finish).1.2 (y, Curve.const y.2.1.finish).2 = y.2.2.join y.2.1 from e2] at this
    · exact absurd ⟨hb, rfl⟩ hn
  obtain ⟨w1, w2, -, w4, w5⟩ := W
  change (way y.2 (Curve.const y.2.1.finish)).Simple at w1
  change (way y.2 (Curve.const y.2.1.finish)).start = _ at w2
  change Φ.Dep (resY Φ.i y.1) (way y.2 (Curve.const y.2.1.finish)) at w4
  change Φ.front (way y.2 (Curve.const y.2.1.finish)) = y.2 at w5
  rw [e2] at w1 w2 w4 w5
  have h3 := N11_4Ssa.near_front T.geo T.base₀ gy.2.1 w1 (w2.trans (turn_zero _)) hh w4
  rw [hP] at h3
  exact ⟨w1, H.link, e1, w4, w5, hP, by have := w4.hit; rw [hP] at this; exact this, off_path T.geo w1 hP, h3⟩

end IGBlueprint.Lib.N11_4Shg
