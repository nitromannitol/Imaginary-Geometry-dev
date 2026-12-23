import IGBlueprint.Lib.N62_8FinDetArr

/-!
# Node 65.3: a short passage run backwards

`flp A s δ`: the passage `A` near the time `s`, run backwards. `Pic`: the picture of 62.8 at a contact, with a wall which runs towards the root of the
stage. `Pic.flip`: then the wall run backwards is in the picture of 62.8.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin

/-- The passage `A` near `s`, run backwards. -/
def flp (A : Passage) (s δ : ℝ) : Passage := ⟨Ioo (-s - δ) (-s + δ), fun t => A.pos (-t), fun a b => A.arg (-b) (-a) + π, 0⟩

variable {A C : Passage} {s δ : ℝ}

theorem flp_mem {t : ℝ} (h : t ∈ Ioo (-s - δ) (-s + δ)) : -t ∈ Icc (s - δ) (s + δ) := ⟨by linarith [h.2], by linarith [h.1]⟩

theorem flp_path (hc : ContinuousOn A.pos (Icc (s - δ) (s + δ))) (hi : InjOn A.pos (Icc (s - δ) (s + δ)))
    (hs : liftedSecants (Icc (s - δ) (s + δ)) A.pos A.arg) : IsPath (flp A s δ) := by
  refine ⟨ordConnected_Ioo, fun t ht => ?_⟩
  have ht' : t ∈ Ioo (-s - δ) (-s + δ) := ht
  obtain ⟨e, he, h1⟩ : ∃ e > 0, Icc (t - e) (t + e) ⊆ Ioo (-s - δ) (-s + δ) := by
    refine ⟨min (t - (-s - δ)) (-s + δ - t) / 2, half_pos (lt_min (by linarith [ht'.1]) (by linarith [ht'.2])), fun x hx => ?_⟩
    have a1 := min_le_left (t - (-s - δ)) (-s + δ - t)
    have a2 := min_le_right (t - (-s - δ)) (-s + δ - t)
    have a3 : 0 < min (t - (-s - δ)) (-s + δ - t) := lt_min (by linarith [ht'.1]) (by linarith [ht'.2])
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm : MapsTo (fun x : ℝ => -x) (Icc (t - e) (t + e)) (Icc (s - δ) (s + δ)) := fun x hx => flp_mem (h1 hx)
  refine ⟨e, he, h1, hc.comp (by fun_prop) hm, fun x hx y hy h => neg_injective (hi (hm hx) (hm hy) h), ?_, fun p hp => ?_⟩
  · refine ContinuousOn.add (hs.1.comp (f := fun p : ℝ × ℝ => (-p.2, -p.1)) (by fun_prop) fun p hp =>
      ⟨hm hp.2.1, hm hp.1, by have := hp.2.2; dsimp only; linarith⟩) continuousOn_const
  · have h2 := N27_3Fin.argOf_neg (hs.2 (-p.2, -p.1) ⟨hm hp.2.1, hm hp.1, by have := hp.2.2; dsimp only; linarith⟩)
    rw [neg_sub] at h2
    exact h2

/-- **The picture at one contact, with a wall which runs towards the root.** `k` to `fresh` are as in `Picture` of 62.8. -/
structure Pic (k θ : ℝ) {U : Window} (h : Fld U) (w : Word) (X : Stage) (g : HField) (d : Receiver)
    (q : ℝ) (A C : Passage) (t x₀ s' t' : ℝ) : Prop where
  pos : 0 < d.radius
  read : OpenReading w d.s d.base q
  cont : ContinuousOn d.F d.rim
  inj : InjOn d.F d.rim
  diff : DifferentiableOn ℂ (localCoord d.F) (points d.cap)
  lift : Lift (points d.cap) (localCoord d.F) d.arg
  maps : MapsTo d.F d.rim (onSphere U)
  field : restrictField d.cap g = coordField d.cap (localCoord d.F) d.arg (chi k) (shift h (θ * chi k))
  time : t ∈ Ioo (0 : ℝ) 1
  base : x₀ ∈ d.base
  at_ : X.path.run t = realPt x₀
  wall : ∃ ε > 0, ∃ ρ : ℝ → ℝ, ρ x₀ = s' ∧ Icc (x₀ - ε) (x₀ + ε) ⊆ d.base ∧
    ContinuousOn ρ (Icc (x₀ - ε) (x₀ + ε)) ∧
    StrictMonoOn (fun x => d.s.opp.sign * ρ x) (Icc (x₀ - ε) (x₀ + ε)) ∧
    ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), ρ x ∈ A.I ∧ d.F (realPt x) = pt (A.pos (ρ x))
  incoming : ∃ s ∈ Ico 0 t, ∃ σ, σ t = t' ∧ Carried d X.path C s t σ
  arcA : A.localArc s'
  pathC : IsPath C
  offset : C.offset = -(θ * chi k)
  fresh : C.fresh t'
  meet : A.pos s' = C.pos t'

variable {k θ q t x₀ s' t' : ℝ} {U : Window} {h : Fld U} {w : Word} {X : Stage} {g : HField} {d : Receiver}

/-- **The wall run backwards** is in the picture of 62.8. -/
theorem Pic.flip (hP : Pic k θ h w X g d q A C t x₀ s' t') : ∃ δ > 0, Icc (s' - δ) (s' + δ) ⊆ A.I ∧ Picture k θ h w X g d q (flp A s' δ) C t x₀ (-s') t' := by
  obtain ⟨δ, hδ, h1, h2, h3, h4⟩ := hP.arcA
  obtain ⟨ε, hε, ρ, e1, e2, e3, e4, e5⟩ := hP.wall
  have hx : x₀ ∈ Icc (x₀ - ε) (x₀ + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨ε', hε', hle, hρ⟩ : ∃ ε' > 0, ε' ≤ ε ∧ ∀ x ∈ Icc (x₀ - ε') (x₀ + ε'), ρ x ∈ Ioo (s' - δ) (s' + δ) := by
    have h5 := (e3.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).eventually
      (Ioo_mem_nhds (show s' - δ < ρ x₀ by linarith) (show ρ x₀ < s' + δ by linarith))
    obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff.1 h5
    refine ⟨min ε (r / 2), lt_min hε (by linarith), min_le_left _ _, fun x hx => h6 ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, min_le_right ε (r / 2)]
  have hsub : Icc (x₀ - ε') (x₀ + ε') ⊆ Icc (x₀ - ε) (x₀ + ε) := Icc_subset_Icc (by linarith) (by linarith)
  have hpath := flp_path h2 h3 h4
  have hsm : -s' ∈ (flp A s' δ).I := show -s' ∈ Ioo (-s' - δ) (-s' + δ) from ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ, h1, hP.pos, hP.read, hP.cont, hP.inj, hP.diff, hP.lift, hP.maps, hP.field, hP.time, hP.base, hP.at_,
    ⟨ε', hε', fun x => -ρ x, congrArg Neg.neg e1, hsub.trans e2, (e3.mono hsub).neg, fun x hx y hy hxy => ?_, fun x hx => ⟨?_, ?_⟩⟩,
    hP.incoming, hpath, hP.pathC, hP.offset, ⟨⟨hpath.arc _ hsm, ⟨hsm, mem_Iic.2 le_rfl⟩, fun N hN hcl => ?_⟩, hP.fresh, ?_⟩⟩
  · have := e4 (hsub hx) (hsub hy) hxy
    have ho : d.s.opp.sign = -d.s.sign := by cases d.s <;> simp [Side.opp, Side.sign]
    simp only [ho] at this ⊢
    linarith
  · have := hρ x hx
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · show _ = pt (A.pos (- -ρ x))
    rw [neg_neg]; exact (e5 x (hsub hx)).2
  · obtain ⟨O, hO, hOo, hsO⟩ := _root_.mem_nhds_iff.1 hN
    have hK : IsCompact (Icc (s' - δ) (s' + δ) \ (fun x : ℝ => -x) ⁻¹' O) := isCompact_Icc.diff (hOo.preimage continuous_neg)
    have hcl' : (flp A s' δ).pos (-s') ∈ A.pos '' (Icc (s' - δ) (s' + δ) \ (fun x : ℝ => -x) ⁻¹' O) := by
      refine closure_minimal ?_ (hK.image_of_continuousOn (h2.mono diff_subset)).isClosed hcl
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨-y, ⟨flp_mem hy.1.1, fun h => hy.2 (hO (by simpa using h))⟩, rfl⟩
    obtain ⟨y, hy, e⟩ := hcl'
    have e : A.pos y = A.pos s' := by rw [e]; show A.pos (- -s') = _; rw [neg_neg]
    have : y = s' := h3 hy.1 ⟨by linarith, by linarith⟩ e
    rw [this] at hy
    exact hy.2 hsO
  · show A.pos (- -s') = _
    rw [neg_neg]; exact hP.meet

end IGBlueprint.Lib.N65_3Fin
