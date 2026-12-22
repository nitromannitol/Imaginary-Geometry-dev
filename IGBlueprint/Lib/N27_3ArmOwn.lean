import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3RaySupport
import IGBlueprint.Lib.N27_3CapCover
import IGBlueprint.Lib.N27_3CapWitness
import IGBlueprint.Lib.N27_3GateData
import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N27_1OpeningWord
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N30_2AroundBase
import IGBlueprint.Lib.N27_3ArmOpening
import IGBlueprint.Lib.N27_3ArmNest
import IGBlueprint.Lib.N27_3_ArmIdentity
import IGBlueprint.Lib.N27_3ArmRays
import IGBlueprint.Lib.N27_3ArmChart
import IGBlueprint.Lib.N27_3ArmStage
import IGBlueprint.Lib.N27_3ArmLaunch
import IGBlueprint.Lib.N27_3ArmPrefix

/-!
# The own arm of node 27.3
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1.Q025 IGBlueprint.Lib.N27_1.Q025.Items

open IGBlueprint.Lib.N21_3 (jCoord_mem chart_jCoord chart_spec)
open IGBlueprint.Lib.N25_6 (exteriorPhase)
open IGBlueprint.Lib.N27_1 (StageOrder)
open IGBlueprint.Lib.N30_2Around (points_around)
open IGBlueprint.Lib.N4_6FieldRead (pullAdd_congr_on)

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

/- Common notation below: `b` a plane ray, `s` the cut time, `f` the translated half sheet
`fun w => K.m (R, spot sw i + w) - z i`, `o` the opening with `o.a = b.lifted ρ s`, and
`q = o.inv ∘ b.jCoord s ∘ f` on `H`, a `CollarMap` by `FlatTransition`. -/

/-! ### Facts used by the assembly (proved) -/

/-- The ray data at time `s` depend only on the ray up to `s`. -/
theorem arm_ray_congr {b b' : PlaneRay} {s : ℝ} (hη : EqOn b.η b'.η (Iic s))
    (hU : EqOn b.U b'.U (Iic s)) (hX : EqOn b.X b'.X (Iic s)) :
    b.trace s = b'.trace s ∧ b.inv s = b'.inv s ∧ b.jCoord s = b'.jCoord s ∧
      b.exterior s = b'.exterior s ∧ (∀ ρ, b.lifted ρ s = b'.lifted ρ s) ∧ b.U s = b'.U s := by
  have ht : b.trace s = b'.trace s := by
    unfold PlaneRay.trace
    rw [hη.image_eq]
  have hUs : b.U s = b'.U s := hU self_mem_Iic
  have hXs : b.X s = b'.X s := hX self_mem_Iic
  refine ⟨ht, ?_, ?_, ?_, fun ρ => ?_, hUs⟩
  · unfold PlaneRay.inv
    rw [ht]
  · unfold PlaneRay.jCoord PlaneRay.j PlaneRay.inv
    rw [ht]
  · unfold PlaneRay.exterior PlaneRay.domain
    rw [ht]
  · unfold PlaneRay.lifted PlaneRay.V
    rw [hUs, hXs]

/-- The launch flank passes to a ray with the same past. -/
theorem arm_flank_congr {b b' : PlaneRay} {s k : ℝ} (hη : EqOn b.η b'.η (Iic s))
    (hU : EqOn b.U b'.U (Iic s)) (hX : EqOn b.X b'.X (Iic s)) {f : ℂ → ℂ} {g : ℂ → ℝ}
    {j : ℤ} {ρ : ℝ} (h : LaunchFlank b s k f g j ρ) : LaunchFlank b' s k f g j ρ := by
  obtain ⟨htr, hinv, hj, hext, hlift, hUs⟩ := arm_ray_congr hη hU hX
  have hQ : ∀ F : ℂ → ℂ, b.extLog s F = b'.extLog s F := by
    intro F
    unfold PlaneRay.extLog
    rw [hext]
  have hph : exteriorPhase b s = exteriorPhase b' s := by
    funext z
    unfold exteriorPhase
    rw [hj, hQ, hQ]
  obtain ⟨h1, h2, h3, h4, h5, h6, o, ho, hv, hu, hrec, hlim, δ, θ, hδc, hδ, hδ0, hθ0, hL, hg,
    hmean⟩ := h
  refine ⟨h1, h2, h3, h4, hext ▸ h5, htr ▸ h6, o, ho.trans (hlift _), hv, hu, ?_, ?_, δ, θ,
    hδc, ?_, hUs ▸ hδ0, hUs ▸ hθ0, hph ▸ hL, hph ▸ hg, fun t ht ht0 => ?_⟩
  · rw [← htr, ← hinv]
    exact hrec
  · rw [← hj]
    exact hlim
  · rw [← hj]
    exact hδ
  · refine (hmean t ht ht0).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have hm : b.mean (Seed.flow k 0 0) s (f w) = b'.mean (Seed.flow k 0 0) s (f w) := by
      have hw1 : f w ∈ b.exterior s := h5 hw
      have hw2 : f w ∈ b'.exterior s := hext ▸ hw1
      unfold PlaneRay.mean
      rw [if_pos hw1, if_pos hw2]
      unfold PlaneRay.extMean PlaneRay.chartTerm
      rw [hlift, hj]
      simp only [hQ]
    simp only [hm, hph]

/-- Coordinates of a regular ray agree up to the earlier exit. -/
theorem arm_stage_agree {U : Window} {z : ℂ} {v : Ray} (h : Transfer.regular U z v) {n m : ℕ}
    (hnm : n ≤ m) :
    Ray.endTime (around U z) v n ≤ Ray.endTime (around U z) v m ∧
      ∀ t ≤ Ray.endTime (around U z) v n, (v n).absolute t = (v m).absolute t := by
  obtain ⟨he, hc, hr, -, -⟩ := h
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ _ => rfl⟩
  | succ m _ ih =>
      have hs := StageOrder he hc hr m
      exact ⟨ih.1.trans hs.1.le, fun t ht => (ih.2 t ht).trans (hs.2 t (ht.trans ih.1))⟩

theorem arm_clock {U : Window} {z : ℂ} {v : Ray} (h : Transfer.regular U z v) {m : ℕ} {t : ℝ}
    (ht : t ≤ Ray.endTime (around U z) v m) :
    (Ray.atClock (around U z) v t).η t = (v m).η t := by
  have hmem : t ≤ Ray.endTime (around U z) v (sInf {n | t ≤ Ray.endTime (around U z) v n}) :=
    Nat.sInf_mem (s := {n | t ≤ Ray.endTime (around U z) v n}) ⟨m, ht⟩
  have hnm : sInf {n | t ≤ Ray.endTime (around U z) v n} ≤ m := Nat.sInf_le ht
  have h1 := congrArg (fun e : PlaneRay => e.η t) ((arm_stage_agree h hnm).2 t hmem)
  simpa [Ray.atClock, PlaneRay.absolute] using h1

/-- The empty word matches an opening word with no location on the outer flat. -/
theorem arm_matches (k : ℝ) {N : Nest} (hN : N.valid) (o : Opening) (hord : o.word.ordered)
    (hloc : ∀ j, o.location j ∉ Ioo N.outer.l N.outer.r) :
    baseLaunch.matchesOn N k o.model := by
  have hl : N.outer.l < 0 := hN.2.2.1.1
  have hr : 0 < N.outer.r := hN.2.2.1.2.1
  intro x hx
  have hnot := IGBlueprint.Lib.N27_1.OpeningWord.word_locations_outside hloc x hx
  have hb : x ∉ range Word.bare.xL ∪ range Word.bare.xR := by
    rintro (⟨i, -⟩ | ⟨i, -⟩) <;> exact i.elim0
  have hwx : baseLaunch.wall x = x := rfl
  have hwo : o.model.wall x = x := rfl
  rw [hwx, hwo]
  refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun hx0 => ?_⟩
  · change x ∈ Word.bare.marks ↔ x ∈ o.word.marks
    unfold Word.marks InteractingSLE.forceJumpSet
    simp only [mem_insert_iff, or_iff_left hnot, or_iff_left hb]
  · have hne : x ≠ 0 := by
      intro h0
      apply hx0
      change x ∈ InteractingSLE.forceJumpSet Word.bare.xL Word.bare.xR
      exact Or.inl h0
    haveI : IsEmpty (Fin Word.bare.left.length) := inferInstanceAs (IsEmpty (Fin 0))
    haveI : IsEmpty (Fin Word.bare.right.length) := inferInstanceAs (IsEmpty (Fin 0))
    change Word.bare.heights k x = o.word.heights k x
    unfold Word.heights InteractingSLE.forceBoundaryData
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : Finset.univ.filter (fun i => x < o.word.xL i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hi
        exact IGBlueprint.Lib.N27_1.OpeningWord.word_locations_outside hloc (o.word.xL i)
          ⟨hx.1.trans hi, (hord.2.1 i).trans_lt hr⟩ (Or.inl ⟨i, rfl⟩)
      rw [if_pos h1, if_pos h1, h2]
      simp
    · have h2 : Finset.univ.filter (fun i => o.word.xR i ≤ x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hi
        exact IGBlueprint.Lib.N27_1.OpeningWord.word_locations_outside hloc (o.word.xR i)
          ⟨hl.trans_le (hord.2.2.2 i), hi.trans_lt hx.2⟩ (Or.inr ⟨i, rfl⟩)
      rw [if_neg h1.not_gt, if_neg h1.not_gt, h2]
      simp

/-- The transition read by the opening. -/
theorem arm_transition (b : PlaneRay) (s : ℝ) (hrec : reciprocalDisk (b.trace s) s (b.inv s))
    (f : ℂ → ℂ) (hfm : MapsTo f H (b.exterior s)) (o : Opening) (hz : 0 < o.z.im)
    {q : ℂ → ℂ} (hqf : ∀ u ∈ H, q u = o.inv (b.jCoord s (f u))) {u : ℂ} (hu : u ∈ H) :
    o.f (q u) = b.jCoord s (f u) := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  have hP : ‖o.poleImage‖ = 1 := by
    unfold Opening.poleImage cis
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_star, one_mul,
      div_self (norm_ne_zero_iff.2 hz0)]
  have hP0 : o.poleImage ≠ 0 := norm_ne_zero_iff.1 (by rw [hP]; exact one_ne_zero)
  have hv := jCoord_mem (e := b) (s := s) hrec (hfm hu)
  have hv1 : ‖b.jCoord s (f u)‖ < 1 := by
    have := hv.1
    rwa [mem_ball_zero_iff] at this
  have hvP : b.jCoord s (f u) - o.poleImage ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, hP] at hv1
    exact lt_irrefl 1 hv1
  have hzz : star o.z - o.z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.star_def, Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  rw [hqf u hu]
  unfold Opening.f Opening.inv
  generalize b.jCoord s (f u) = v at hvP ⊢
  have h1 : (v * star o.z - o.poleImage * o.z) / (v - o.poleImage) - o.z =
      v * (star o.z - o.z) / (v - o.poleImage) := by
    rw [div_sub' hvP]
    congr 1
    ring
  have h2 : (v * star o.z - o.poleImage * o.z) / (v - o.poleImage) - star o.z =
      o.poleImage * (star o.z - o.z) / (v - o.poleImage) := by
    rw [div_sub' hvP]
    congr 1
    ring
  rw [h1, h2]
  field_simp

/-- The image of the collar in the old domain stays in the closure of any set holding the
interior values. -/
theorem arm_image (b : PlaneRay) (s : ℝ) (hrec : reciprocalDisk (b.trace s) s (b.inv s))
    (f : ℂ → ℂ) (hfm : MapsTo f H (b.exterior s)) (o : Opening) (hz : 0 < o.z.im)
    {q : ℂ → ℂ} {r ρ : ℝ} (hq : CollarMap q r) (hρr : ρ ≤ r)
    (hqf : ∀ u ∈ H, q u = o.inv (b.jCoord s (f u)))
    (hlim : ∀ t ∈ Ioo (-ρ) ρ, ∃ p, Tendsto f (𝓝[H] (t : ℂ)) (𝓝 p))
    {S : Set ℂ} (hS : ∀ u ∈ H, f u ∈ S) :
    ∀ u ∈ H ∪ Complex.ofReal '' Ioo (-ρ) ρ, localCoord (b.inv s) (o.f (q u)) ∈ closure S := by
  have hchart : ∀ x ∈ b.exterior s, localCoord (b.inv s) (b.jCoord s x) = x :=
    fun x hx => chart_jCoord (e := b) (s := s) hrec hx
  rintro u (hu | ⟨t, ht, rfl⟩)
  · rw [arm_transition b s hrec f hfm o hz hqf hu, hchart _ (hfm hu)]
    exact subset_closure (hS u hu)
  obtain ⟨p, hp⟩ := hlim t ht
  haveI : (𝓝[H] (t : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
    rw [this]
    simp
  have hpS : p ∈ closure S :=
    mem_closure_of_tendsto hp (eventually_nhdsWithin_of_forall fun w hw => hS w hw)
  have htr : (t : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 hρr⟩
  have hHopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hqc : ContinuousAt q (t : ℂ) :=
    hq.diff.continuousOn.continuousAt ((hHopen.union isOpen_ball).mem_nhds (Or.inr htr))
  have him : (q (t : ℂ)).im = 0 :=
    (hq.real t ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 hρr⟩).1
  have hden : q (t : ℂ) - star o.z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [Complex.star_def, Complex.sub_im, Complex.conj_im, Complex.zero_im, him] at this
    linarith
  have hfc : ContinuousAt o.f (q (t : ℂ)) := by
    unfold Opening.f
    exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const) hden
  have h1 : Tendsto (fun w => b.jCoord s (f w)) (𝓝[H] (t : ℂ)) (𝓝 (o.f (q (t : ℂ)))) := by
    have h0 : Tendsto (fun w => o.f (q w)) (𝓝[H] (t : ℂ)) (𝓝 (o.f (q (t : ℂ)))) :=
      (ContinuousAt.comp (g := o.f) (f := q) hfc hqc).tendsto.mono_left nhdsWithin_le_nhds
    exact h0.congr' (eventually_nhdsWithin_of_forall fun w hw =>
      arm_transition b s hrec f hfm o hz hqf hw)
  have hpt : Continuous (fun w : ℂ => pt w) := OnePoint.continuous_coe
  have hmem : ∀ w ∈ H, pt (b.jCoord s (f w)) ∈ disc := fun w hw =>
    ⟨_, (jCoord_mem (e := b) (s := s) hrec (hfm hw)).1, rfl⟩
  have h2 : Tendsto (fun w => pt (b.jCoord s (f w))) (𝓝[H] (t : ℂ))
      (𝓝[closure disc] (pt (o.f (q (t : ℂ))))) :=
    tendsto_nhdsWithin_iff.2 ⟨(hpt.tendsto _).comp h1,
      eventually_nhdsWithin_of_forall fun w hw => subset_closure (hmem w hw)⟩
  have hcl : pt (o.f (q (t : ℂ))) ∈ closure disc :=
    mem_closure_of_tendsto ((hpt.tendsto _).comp h1)
      (eventually_nhdsWithin_of_forall fun w hw => hmem w hw)
  have h3 := (hrec.1.2 _ hcl).tendsto.comp h2
  have h4 : Tendsto (fun w => b.inv s (pt (b.jCoord s (f w)))) (𝓝[H] (t : ℂ)) (𝓝 (pt p)) := by
    refine ((hpt.tendsto p).comp hp).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have hm := jCoord_mem (e := b) (s := s) hrec (hfm hw)
    change pt (f w) = b.inv s (pt (b.jCoord s (f w)))
    rw [chart_spec hrec hm]
    exact congrArg pt (chart_jCoord (e := b) (s := s) hrec (hfm hw)).symm
  have h5 := tendsto_nhds_unique h3 h4
  have h6 : localCoord (b.inv s) (o.f (q (t : ℂ))) = p := by
    change value (b.inv s (pt (o.f (q (t : ℂ))))) = p
    rw [h5]
    rfl
  rw [h6]
  exact hpS

/-- The assembly (statement copied from `CapRoot.lean`). -/
theorem own_arm (hk : flowing k) (hf : FlatTransition)
    (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (hF : OrdinaryFamily d k P z θ h γ) (V : Window) (hV : V ≤ d.U)
    (U' : Window) (hU' : ConformalDisk U') (hUV : closure (points U') ⊆ points V)
    (c : CutCode) (R : Ω → Store d.U) (M : Ω → Fld d.U) (hs : Saved d P z h γ c R M)
    (a : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points U')
    (S : DiskSheet (U := d.U) z c U' a ρ) (sw : Bool) (pole : ℂ) (hpole : ‖pole‖ = 1)
    (K : HalfSheet S sw pole) (j : Fin 2 → ℤ) :
    ∃ F : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℂ, ∃ A : Fin 2 → ℚ × ℚ → Store d.U → ℂ → ℝ,
      (∀ i n, Measurable fun q : Store d.U × ℂ => F i n q.1 q.2) ∧
      (∀ i n, Measurable fun q : Store d.U × ℂ => A i n q.1 q.2) ∧
      ∀ᵐ x ∂P, (∀ i, Transfer.regular d.U (z i) (γ x i)) →
        (∀ i, ((c i).1 : ℝ) ≤ Ray.endTime (around d.U (z i)) (γ x i) (c i).2) →
        R x = cutReport d.U z c (γ x) (d.gauge.pin (M x)) →
        R x ∈ TipReports z c U' a → S.Ordered sw pole (R x) →
        ∀ ρ' : Fin 2 → ℝ,
          (∀ i, LaunchFlank (γ x i (c i).2) ((c i).1 : ℝ) k
              (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
              (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) ∧
            ClearNear (fun w => K.m (R x, (spot sw i : ℂ) + w))
              (past z c (1 - i) (R x) ∪ (points U')ᶜ) (ρ' i)) →
          ∀ (e : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℂ),
            (∀ i, PreTrack H (fun w => K.m (R x, w)) (spot sw i)
              (Passage.ray d.U (z i) (γ x i) k (θ i)) ((c i).1 : ℝ) (e i) (p i)) →
            ∀ i : Fin 2, ∃ N ∈ listedNests, ∃ n : ℚ × ℚ, ∃ m : ℕ, ∃ r₀ x₀ : ℚ,
              let U := around d.U (z i)
              let q := Seed.flow k 0 0
              let b := γ x i m
              let o : Opening := ⟨b.lifted q.ρ ((c i).1), ⟨n.1, n.2⟩, r₀, x₀⟩
              let y := o.fromExit N q ((c i).1) (b, moveField U (z i) (θ i * q.σ) (h x))
              (((((c i).1 : ℚ)) : ℝ) < Ray.endTime U (γ x i) m ∧ o.usable N ∧ o.unforced ∧
                baseLaunch.matchesOn N k o.model ∧
                MapsTo (localCoord (b.inv ((c i).1)) ∘ o.f)
                  (closure (points N.outer.inside)) (points (exhauster U m))) ∧
              ∃ B : Launch,
                B.word = (armGate k sw θ j).steps.word k (spot sw i) (θ i - fullTurn * j i) ∧
                B.valid N ∧ baseLaunch.matchesOn N k B ∧
                EqOn (F i n (R x)) (localCoord B.embed) (points N.middle.inside) ∧
                EqOn (A i n (R x)) B.arg (points N.middle.inside) ∧
                (∀ v ∈ closure (onSphere N.outer.inside), value v ∈ QuantumZipper.Hbar ∧
                  Tendsto (fun w => pt (F i n (R x) w)) (𝓝[IGBlueprint.H] (value v))
                    (𝓝 (B.embed v))) ∧
                (∃ C : Set ℂ, IsCompact C ∧
                  C ⊆ H ∪ Complex.ofReal '' Ioo (spot sw i - ρ' i) (spot sw i + ρ' i) ∧
                  MapsTo (fun w => localCoord B.embed w + (spot sw i : ℂ))
                    (points N.middle.inside) C ∧
                  MapsTo (p i) (Icc ((c i).1 : ℝ) (e i)) C) ∧
                (∃ l : ℂ → ℝ,
                  (∀ w ∈ points N.middle.inside,
                    l w = K.arg (R x, localCoord B.embed w + (spot sw i : ℂ)) + B.arg w
                      + (j i : ℝ) * fullTurn) ∧
                  y.2 = pullAdd N.middle.inside
                    (fun w => K.m (R x, localCoord B.embed w + (spot sw i : ℂ)))
                    (fun w => θ i * chi k - chi k * l w) (restrictField V (h x))) ∧
                ∀ cv : Curve, cv.start = pt 0 → cv.trace ⊆ closure half →
                  B.segment N cv = y.1 →
                  (initialArc (p i) ((c i).1 : ℝ) (e i)).Prefix
                    (cv.map (translate (spot sw i))) := by
  obtain ⟨F, A, hFm, hAm, hchart⟩ :=
    ownArm_chart hk d P z θ h γ hF V hV U' hU' hUV c R M hs a ρ hρ ha S sw pole hpole K j
  refine ⟨F, A, hFm, hAm, ?_⟩
  filter_upwards [hchart, arm_rays d P z θ h γ hF] with x hx hrays hreg htime hR hTip hOrd ρ' hfl
    e p hp i
  obtain ⟨hflank, -⟩ := hfl i
  have hfl' := hflank
  obtain ⟨hρ0, hρ4, hfd, hfi, hfm, hflim, o₀, ho₀, hv₀, hu₀, hrec, hjlim, -⟩ := hfl'
  obtain ⟨n, r₀, x₀, hov, hou⟩ := arm_opening o₀ hv₀ hu₀
  obtain ⟨o, hodef⟩ : ∃ o : Opening, o = ⟨(γ x i (c i).2).lifted (Seed.flow k 0 0).ρ ((c i).1),
      ⟨n.1, n.2⟩, (r₀ : ℝ), (x₀ : ℝ)⟩ := ⟨_, rfl⟩
  have hoa : o.a = (γ x i (c i).2).lifted (Seed.flow k 0 0).ρ ((c i).1) := by rw [hodef]
  have hoo : o = ⟨o₀.a, ⟨n.1, n.2⟩, (r₀ : ℝ), (x₀ : ℝ)⟩ := by rw [hodef, ho₀]
  have hov' : o.valid := by rw [hoo]; exact hov
  have hou' : o.unforced := by rw [hoo]; exact hou
  have hz : 0 < o.z.im := by
    have h1 := hov'.2.1
    have h2 := hov'.2.2.1
    linarith
  have hevlim : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∃ q ∈ (γ x i (c i).2).trace ((c i).1),
      Tendsto (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i) (𝓝[H] (t : ℂ)) (𝓝 q) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hρ0) hρ0] with t ht using hflim t ht
  obtain ⟨r, hr, φ, hqd, hqf, hq0, hqH, hqi, hqm, hqre⟩ :=
    hf (γ x i (c i).2) ((c i).1) (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i) o hrec hfd hfi
      hfm hevlim (by rw [hoa, ← ho₀]; exact hjlim) hz
  have hq : CollarMap φ r := ⟨hqd, hq0, hqH, hqi, hqm, hqre⟩
  set ρ₁ : ℝ := min (min (ρ' i) r) (1 / 4) with hρ₁
  have hρ1pos : 0 < ρ₁ := lt_min (lt_min hρ0 hr) (by norm_num)
  have hρ1ρ : ρ₁ ≤ ρ' i := (min_le_left _ _).trans (min_le_left _ _)
  have hρ1r : ρ₁ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hρ14 : ρ₁ ≤ 1 / 4 := min_le_right _ _
  have hIoo : Ioo (-ρ₁) ρ₁ ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hρ1r) hρ1r
  have hq₁ : CollarMap φ ρ₁ :=
    ⟨hqd.mono (union_subset_union_right _ (ball_subset_ball hρ1r)), hq0, hqH,
      hqi.mono (union_subset_union_right _ (image_mono hIoo)), hqm.mono hIoo,
      fun t ht => hqre t (hIoo ht)⟩
  have hqf' : ∀ u ∈ H, φ u = o.inv ((γ x i (c i).2).jCoord ((c i).1)
      (K.m (R x, (spot sw i : ℂ) + u) - z i)) := fun u hu => hqf hu
  obtain ⟨hF', hA, hA0⟩ := hx hreg htime hR hTip hOrd i n (r₀ : ℝ) (x₀ : ℝ)
    (by rw [hodef] at hz; exact hz) (ρ' i) hflank r φ hr hq (by rw [← hodef]; exact hqf)
  obtain ⟨hse, hpc, hpi, hps, hsI, hpW, hpf, -⟩ := hp i
  have he : Ray.live (around d.U (z i)) (γ x i) (e i) := hsI (right_mem_Icc.2 hse.le)
  have hmaps : ∀ u ∈ H, K.m (R x, (spot sw i : ℂ) + u) ∈ points U' := by
    intro u hu
    have h1 : (spot sw i : ℂ) + u ∈ H := by
      change 0 < ((spot sw i : ℂ) + u).im
      rw [Complex.add_im, Complex.ofReal_im, zero_add]
      exact hu
    have h2 := (K.chart (R x)).2.1.mapsTo h1
    have h3 : reportDomain z c U' a ρ (R x) ⊆ points U' := by
      unfold reportDomain
      split_ifs
      · exact (connectedComponentIn_subset _ _).trans sdiff_subset
      · exact ha
    exact h3 h2
  have hUV' : points V ⊆ points d.U := hV
  set Q : Set ℂ := (fun v => v - z i) '' closure (points U') with hQdef
  have hQc : IsCompact Q := hU'.1.image (continuous_id.sub continuous_const)
  have hQU : Q ⊆ points (around d.U (z i)) := by
    rintro v ⟨y, hy, rfl⟩
    by_cases htop : d.U = ⊤
    · have : around d.U (z i) = ⊤ := by simp [around, htop]
      rw [this]
      trivial
    · rw [points_around htop]
      change y - z i + z i ∈ points d.U
      rw [sub_add_cancel]
      exact hUV' (hUV hy)
  obtain ⟨m, hnm, hsm, hem, hQm, hη, hUa, hXa⟩ :=
    arm_stage d.U (z i) (γ x i) (hreg i) ((c i).1) (e i) (c i).2 (htime i) he hQc hQU
  have hflank_b := arm_flank_congr hη.symm hUa.symm hXa.symm hflank
  obtain ⟨-, hinv, hjc, -, hlift, -⟩ := arm_ray_congr hη.symm hUa.symm hXa.symm
  have hX0 := (hrays i (c i).2).2 (c i).1 (htime i)
  have hloc0 : ∀ jj, o.location jj ≠ 0 := by
    intro jj
    have hg := IGBlueprint.Lib.N27_1.OpeningWord.gap_lifted' o hoa jj
    have hgm : o.a.gap jj ∈ Ioo 0 (2 * π) := by
      rw [hg]
      unfold fullTurn
      exact ⟨by linarith [hX0.2], by linarith [hX0.1]⟩
    refine IGBlueprint.Lib.N27_1.OpeningWord.location_ne_zero o hz jj hgm fun hpv => ?_
    apply hov'.2.2.2.1 jj
    rw [← arm_cis_pivot o hz, ← hpv]
    unfold CircleWord.gap CircleWord.offset cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(o.a.turns jj), ?_⟩
    push_cast
    ring
  set C : Set ℂ := (fun t => p i t - (spot sw i : ℂ)) '' Icc (((c i).1 : ℝ)) (e i) with hCdef
  have hCc : IsCompact C := isCompact_Icc.image_of_continuousOn (hpc.sub continuousOn_const)
  have hpH' : ∀ t ∈ Ioc (((c i).1 : ℝ)) (e i), p i t - (spot sw i : ℂ) ∈ H := by
    intro t ht
    change 0 < (p i t - (spot sw i : ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hpW ht
  have hCH : ∀ w ∈ C, w ∈ H ∨ w = 0 := by
    rintro w ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · right
      change p i t - (spot sw i : ℂ) = 0
      rw [← h1, hps, sub_self]
    · exact Or.inl (hpH' t ⟨h1, ht.2⟩)
  have hzq : o.z ∉ φ '' H := by
    rintro ⟨u, hu, hzu⟩
    have h1 := arm_transition _ _ hrec _ hfm o hz hqf' hu
    rw [hzu] at h1
    have h2 : o.f o.z = 0 := by simp [Opening.f]
    rw [h2] at h1
    exact (jCoord_mem (e := γ x i (c i).2) hrec (hfm hu)).2 h1.symm
  obtain ⟨N, hNm, hCN, hNsub, hwN, hEN⟩ := arm_nest hq hCc hCH hρ1pos hρ1r
    (finite_range o.location) (fun ⟨jj, hjj⟩ => hloc0 jj hjj) hz hzq
  have hN : N.valid := valid_of_listed hNm
  have husable : o.usable N := ⟨hov', hN, hwN⟩
  have hρs : -2 < (Seed.flow k 0 0).ρ := by
    simp only [Seed.flow, mul_zero, zero_div, add_zero]
    linarith [hk.2]
  have hmatch : baseLaunch.matchesOn N k o.model :=
    arm_matches k hN o (IGBlueprint.Lib.N27_1.OpeningWord.word_ready_lifted o hov' hz hρs hoa).1
      (fun jj h => hEN _ h ⟨jj, rfl⟩)
  have hlimρ : ∀ t ∈ Ioo (-ρ₁) ρ₁, ∃ q, Tendsto
      (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i) (𝓝[H] (t : ℂ)) (𝓝 q) := by
    intro t ht
    obtain ⟨q, -, hq'⟩ := hflim t (Ioo_subset_Ioo (neg_le_neg hρ1ρ) hρ1ρ ht)
    exact ⟨q, hq'⟩
  have hQmap : MapsTo (localCoord ((γ x i m).inv ((c i).1)) ∘ o.f)
      (closure (points N.outer.inside)) Q := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := hNsub hw
    have h1 := arm_image _ _ hrec _ hfm o hz hq hρ1r hqf' hlimρ
      (S := (fun v => v - z i) '' points U') (fun u hu => ⟨_, hmaps u hu, rfl⟩) u hu
    have h2 : closure ((fun v => v - z i) '' points U') = Q :=
      ((Homeomorph.subRight (z i)).image_closure (points U')).symm
    rw [h2] at h1
    change localCoord ((γ x i m).inv ((c i).1)) (o.f (φ u)) ∈ Q
    rw [← hinv]
    exact h1
  obtain ⟨B, hBw, hBv, hBm, hBF, hBA, hBbd, hBq, C₁, hC₁c, hC₁s, hC₁m⟩ :=
    ownArm_launch hk sw θ j i hq hρ1pos hρ1r hρ14 hN hNsub hF' hA hA0
  refine ⟨N, hNm, n, m, r₀, x₀, ?_⟩
  intro U qs b o' y
  have ho' : o' = o := by
    rw [hodef]
    change Opening.mk ((γ x i m).lifted (Seed.flow k 0 0).ρ ((c i).1)) _ _ _ = _
    rw [← hlift]
  have hybv : y = o.fromExit N (Seed.flow k 0 0) ((c i).1)
      (b, moveField (around d.U (z i)) (z i) (θ i * (Seed.flow k 0 0).σ) (h x)) := by
    change o'.fromExit N (Seed.flow k 0 0) ((c i).1) _ = _
    rw [ho']
  have hjb : b.jCoord ((c i).1) = (γ x i (c i).2).jCoord ((c i).1) := hjc.symm
  have hqfb : ∀ u ∈ H, φ u = o.inv (b.jCoord ((c i).1)
      (K.m (R x, (spot sw i : ℂ) + u) - z i)) := by
    intro u hu
    rw [hjb]
    exact hqf' u hu
  have hfmb : MapsTo (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i) H
      (b.exterior ((c i).1)) := hflank_b.2.2.2.2.1
  have hrecb : reciprocalDisk (b.trace ((c i).1)) ((c i).1) (b.inv ((c i).1)) := by
    obtain ⟨-, -, -, -, -, -, o₁, -, -, -, hrec₁, -⟩ := hflank_b
    exact hrec₁
  have hQmap' : MapsTo (localCoord (b.inv ((c i).1)) ∘ o.f)
      (closure (points N.outer.inside)) Q := hQmap
  refine ⟨⟨hsm, ho' ▸ husable, ho' ▸ hou', ho' ▸ hmatch, ?_⟩, B, hBw, hBv, hBm, hBF, hBA, hBbd,
    ⟨C₁ ∪ p i '' Icc (((c i).1 : ℝ)) (e i), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [ho']
    exact hQmap'.mono_right hQm
  · exact hC₁c.union (isCompact_Icc.image_of_continuousOn hpc)
  · refine union_subset (hC₁s.trans (union_subset_union_right _ (image_mono
      (Ioo_subset_Ioo (by linarith) (by linarith))))) ?_
    rintro w ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · right
      refine ⟨spot sw i, ⟨by linarith, by linarith⟩, ?_⟩
      rw [← h1, hps]
    · exact Or.inl (hpW ⟨h1, ht.2⟩)
  · exact hC₁m.mono_right subset_union_left
  · exact fun t ht => Or.inr ⟨t, ht, rfl⟩
  · refine ⟨fun w => K.arg (R x, localCoord B.embed w + (spot sw i : ℂ)) + B.arg w
      + (j i : ℝ) * fullTurn, fun _ _ => rfl, ?_⟩
    have hfV : ∀ u ∈ H, (K.m (R x, (spot sw i : ℂ) + u) - z i) + z i ∈ points V := by
      intro u hu
      rw [sub_add_cancel]
      exact hUV (subset_closure (hmaps u hu))
    have hFq : ∀ u ∈ H, F i n (R x) (φ u) = u := by
      intro u hu
      rw [hF' ⟨u, hu, rfl⟩]
      exact (hqi.mono subset_union_left).leftInvOn_invFunOn hu
    have hid := arm_identity hk d (z i) (θ i) (h x) V hV b ((c i).1)
      (fun w => K.m (R x, (spot sw i : ℂ) + w) - z i)
      (fun w => K.arg (R x, (spot sw i : ℂ) + w)) (j i) (ρ' i) hflank_b hfV o
      (hoa.trans (hlift _)) husable hq₁ hqfb hNsub hFq hA hA0
    rw [hybv, hid]
    refine pullAdd_congr_on _ (fun w hw => ?_) (fun w hw => ?_)
    · change K.m (R x, (spot sw i : ℂ) + F i n (R x) w) - z i + z i = _
      rw [sub_add_cancel, hBF hw, add_comm]
    · change _ = θ i * chi k - chi k * (K.arg (R x, localCoord B.embed w + (spot sw i : ℂ))
        + B.arg w + (j i : ℝ) * fullTurn)
      rw [hBF hw, hBA hw, add_comm (localCoord B.embed w)]
  · intro cv hc1 hc2 hc3
    have hstop : (b.η (Ray.endTime (around d.U (z i)) (γ x i) m)) ∉ Q := by
      have h1 := ((hreg i).2.1 m).1.1
      exact fun h2 => h1 (hQm h2)
    have hpHb : ∀ t ∈ Ioc (((c i).1 : ℝ)) (e i), p i t - (spot sw i : ℂ) ∈ H ∧
        K.m (R x, (spot sw i : ℂ) + (p i t - (spot sw i : ℂ))) - z i = b.η t := by
      intro t ht
      refine ⟨hpH' t ht, ?_⟩
      have htI : t ∈ {t | Ray.live (around d.U (z i)) (γ x i) t} := hsI (Ioc_subset_Icc_self ht)
      have h1 := (hreg i).2.2.2.2.2.2.2.2.2.2 t htI
      have h2 : K.m (R x, p i t) =
          Complex.exp (deck 0 (Ray.logPath (around d.U (z i)) (γ x i) t)) + z i := hpf t ht
      have h3 : deck 0 (Ray.logPath (around d.U (z i)) (γ x i) t) =
          Ray.logPath (around d.U (z i)) (γ x i) t := by simp [deck]
      rw [add_sub_cancel, h2, h3, add_sub_cancel_right, h1]
      exact arm_clock (hreg i) (ht.2.trans hem)
    exact arm_prefix b ((c i).1) (e i) _ hse hem hsm (hrays i m).1 hrecb _ hfmb (p i)
      (spot sw i) hpc hpi hps hpHb o (hoa.trans (hlift _)) husable hq₁ hqfb hNsub
      (fun t ht => hCN ⟨_, ⟨t, ht, rfl⟩, rfl⟩) hQmap' hstop B hBv hBq cv hc1 hc2
      (hc3.trans (by rw [hybv]; rfl))

end IGBlueprint.Lib.N27_3
