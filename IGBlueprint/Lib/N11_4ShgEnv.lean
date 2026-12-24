import IGBlueprint.Lib.N11_4ShgDet
import IGBlueprint.Lib.N11_4ShgTrp

/-! # Node 11.4, the rule of a walk: the environments

`RecOK`: a Borel function `K` of what the reference sees gives the recorded part of the flank. `stop_ex`, `stop_leg`: from a point of `K` the walk follows the
flank to a stop, and the way is determined by what the reference sees. `start_foot`, `start_free`: the points at which the ways begin are on `K`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref Env see)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {n : ℕ} {B Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph}
  {y y' : Env} {K : Ref → Curve}

/-- The recorded part of the flank, read by the reference. -/
structure RecOK (Φ : Strand A) (G : Set (Curve × Curve)) (K : Ref → Curve) : Prop where
  meas : Measurable K
  trk : ∀ y : Env, y.1 ∈ goodV Φ G → ∃ θ β, Trk Φ (resY Φ.i y.1) θ β ∧ seg (fh Φ (resY Φ.i y.1)) θ β = K (see y)

theorem exists_rec (T : N11_4Sch.Site Φ Dm) (G : Set (Curve × Curve)) : ∃ K, RecOK Φ G K := by
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · obtain ⟨θ, β, h⟩ := track_up hi T.hp T.geo T.ok
    refine ⟨fun _ => seg (alongRay Φ.s).run θ β, measurable_const, fun y _ => ⟨θ, β, h _, by rw [fh_up hi]⟩⟩
  · refine ⟨fun z => z.1.2.rev, N11_3Fin.meas_rev.comp measurable_fst.snd, fun y hy => ?_⟩
    obtain ⟨θ, β, h1, h2⟩ := track_down hi T.hp T.geo T.ok hy.2.1
    refine ⟨θ, β, h1, h2.trans ?_⟩
    rw [hy.2.2.2.2]; rfl

theorem par_at (X : Fam Φ n B G w φ f) (hy : y.1 ∈ goodV Φ G) : ∃ g, Par Φ (resY Φ.i y.1) (φ y.1) g :=
  exists_par hy.2.1 hy.1.1 (X.bed _ hy).1.bed

theorem on_rec {Y : Curve} {ψ : SphereMap} {g : ℝ → ℝ} {θ β : ℝ} (hY : Before Φ Y) (P : Par Φ Y ψ g) (H : Trk Φ Y θ β) {r : ℝ} (hr : 0 ≤ r) :
    fp (sd Φ) ψ r ∈ (seg (fh Φ Y) θ β).trace ↔ g r ∈ Icc θ β := by
  have F := flk hY
  rw [seg_mem F.cont H.memθ H.memβ H.lt.le]
  constructor
  · rintro ⟨u, hu, e⟩
    have := F.inj (mem_I H.memθ H.memβ hu) (P.mem hr) (by rw [e, (P.at_ r hr).2])
    exact this ▸ hu
  · exact fun h => ⟨_, h, (P.at_ r hr).2⟩

/-- From a point of the record the walk follows the flank to a stop. -/
theorem stop_ex (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) (hy : y.1 ∈ goodV Φ G) {r₀ : ℝ} (h0 : 0 ≤ r₀)
    (h1 : fp (sd Φ) (φ y.1) r₀ ∈ (K (see y)).trace) : ∃ r₁, Stop Φ (w y.1) (φ y.1) r₀ r₁ := by
  obtain ⟨θ, β, H, e⟩ := hK.trk y hy
  obtain ⟨g, P⟩ := par_at X hy
  rw [← e, on_rec hy.2.1 P H h0] at h1
  obtain ⟨r₁, h2, -⟩ := goes T.hp T.geo T.ok hy.2.1 hy.1.1 (X.bed _ hy).1 H P h0 h1.2
  exact ⟨r₁, h2⟩

/-- **The way is determined by what the reference sees.** -/
theorem stop_leg (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) (hy : y.1 ∈ goodV Φ G) (hy' : y'.1 ∈ goodV Φ G) (es : see y = see y')
    {r₀ r₁ r₀' r₁' : ℝ} (h0 : 0 ≤ r₀) (h0' : 0 ≤ r₀') (h1 : fp (sd Φ) (φ y.1) r₀ ∈ (K (see y)).trace)
    (e0 : fp (sd Φ) (φ y.1) r₀ = fp (sd Φ) (φ y'.1) r₀') (h : Stop Φ (w y.1) (φ y.1) r₀ r₁) (h' : Stop Φ (w y'.1) (φ y'.1) r₀' r₁') :
    leg (sd Φ) (φ y.1) r₀ r₁ = leg (sd Φ) (φ y'.1) r₀' r₁' := by
  obtain ⟨θ, β, H, e⟩ := hK.trk y hy
  obtain ⟨θ', β', H', e'⟩ := hK.trk y' hy'
  obtain ⟨g, P⟩ := par_at X hy
  obtain ⟨g', P'⟩ := par_at X hy'
  have h1' : fp (sd Φ) (φ y'.1) r₀' ∈ (K (see y')).trace := by rw [← e0, ← es]; exact h1
  rw [← e, on_rec hy.2.1 P H h0] at h1
  rw [← e', on_rec hy'.2.1 P' H' h0'] at h1'
  have b := (X.bed _ hy).1
  have b' := (X.bed _ hy').1
  obtain ⟨q, h2, h3⟩ := goes T.hp T.geo T.ok hy.2.1 hy.1.1 b H P h0 h1.2
  obtain ⟨q', h2', h3'⟩ := goes T.hp T.geo T.ok hy'.2.1 hy'.1.1 b' H' P' h0' h1'.2
  rw [stop_unique h2 h] at h3
  rw [stop_unique h2' h'] at h3'
  exact leg_det ⟨hy.2.1, hy'.2.1, P, P', H, H', by rw [e, e', es]⟩ hy.1.1 hy'.1.1 b b' h0 h0' h1 h1' e0 h h' h3 h3'

/-- A point of the flank off the windows. -/
theorem start_foot (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) (hy : y.1 ∈ goodV Φ G) {p : Sph} (hp : p ∈ wal Φ (resY Φ.i y.1))
    (hn : p ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b) : ∃ r₀, 0 ≤ r₀ ∧ fp (sd Φ) (φ y.1) r₀ = p ∧ p ∈ (K (see y)).trace := by
  obtain ⟨θ, β, H, e⟩ := hK.trk y hy
  obtain ⟨g, P⟩ := par_at X hy
  rw [← (flk hy.2.1).img] at hp
  obtain ⟨u, hu, rfl⟩ := hp
  have h1 : θ ≤ u := not_lt.1 fun h => hn (Or.inl (H.na u ⟨hu.1, h.le⟩))
  have h2 : u ≤ β := not_lt.1 fun h => hn (Or.inr (H.nb u ⟨h.le, hu.2⟩))
  obtain ⟨r, hr, er⟩ := P.onto u ⟨hu.1, h2.trans_lt H.hi⟩
  have e1 : fp (sd Φ) (φ y.1) r = fh Φ (resY Φ.i y.1) u := by rw [← (P.at_ r hr).2, er]
  refine ⟨r, hr, e1, ?_⟩
  rw [← e1, ← e, on_rec hy.2.1 P H hr, er]
  exact ⟨h1, h2⟩

/-- The first point at the gate of an end without a box. -/
theorem start_free (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) (hy : y.1 ∈ goodV Φ G) (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) {r₀ : ℝ} (h0 : 0 ≤ r₀)
    (h1 : fp (sd Φ) (φ y.1) r₀ ∈ Φ.W Φ.a) (h2 : ∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) (φ y.1) q ∉ Φ.W Φ.a) : fp (sd Φ) (φ y.1) r₀ ∈ (K (see y)).trace := by
  obtain ⟨θ, β, H, e⟩ := hK.trk y hy
  obtain ⟨g, P⟩ := par_at X hy
  obtain ⟨ω, hω, a1, a2, -⟩ := H.hit hb
  obtain ⟨r, hr, er⟩ := P.onto ω ⟨H.lo.trans hω.1, hω.2.trans_lt H.hi⟩
  have e1 : fp (sd Φ) (φ y.1) r = fh Φ (resY Φ.i y.1) ω := by rw [← (P.at_ r hr).2, er]
  have h3 : r₀ ≤ r := not_lt.1 fun h => h2 r hr h (e1 ▸ a1)
  have h4 : ω ≤ g r₀ := not_lt.1 fun h => a2 _ (P.mem h0) h (by rw [(P.at_ r₀ h0).2]; exact h1)
  have h5 : g r₀ ≤ g r := P.mono.monotoneOn h0 hr h3
  rw [← e, on_rec hy.2.1 P H h0]
  exact ⟨hω.1.trans h4, h5.trans (er.trans_le hω.2)⟩

end IGBlueprint.Lib.N11_4Shg
