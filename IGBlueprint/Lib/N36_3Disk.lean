import IGBlueprint.Lib.N36_3Order
import IGBlueprint.Lib.N7_4ShieldUniq
import IGBlueprint.Lib.N59_2CoverNeighborhood
import IGBlueprint.Lib.N20_2ColD
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N29_5Chart
import IGBlueprint.Lib.N7_1Check

/-!
# Node 36.3: the closed half plane read in the disk

`toDisk` inverts the Cayley map on the closed half plane. Branches and their completions stay in
the closed half plane (`loop_in_half`), and finiteness of large loops in the disk passes to every
bounded Jordan domain (`transport`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

theorem toDisk_pole : toDisk pole = 1 := rfl

theorem toDisk_pt (v : ℂ) : toDisk (pt v) = (v - Complex.I)/(v + Complex.I) := rfl

theorem add_I_ne {v : ℂ} (hv : 0 ≤ v.im) : v + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem im_of_mem_closure_half {v : ℂ} (h : pt v ∈ closure half) : 0 ≤ v.im := by
  rw [N29_5.closure_half] at h
  rcases h with h | ⟨w, hw, e⟩
  · exact absurd h (OnePoint.coe_ne_infty v)
  · rw [← OnePoint.coe_injective e]
    exact hw

theorem toDisk_mem {x : Sph} (hx : x ∈ closure half) :
    toDisk x ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  induction x using OnePoint.rec with
  | infty => exact (norm_one (α := ℂ)).le
  | coe v =>
    have hv := im_of_mem_closure_half hx
    change ‖(v - Complex.I)/(v + Complex.I)‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.2 (add_I_ne hv))]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith

theorem cayley_toDisk {x : Sph} (hx : x ∈ closure half) : N7_4.cayley (toDisk x) = x := by
  induction x using OnePoint.rec with
  | infty => exact if_pos rfl
  | coe v =>
    have h0 := add_I_ne (im_of_mem_closure_half hx)
    have h1 : (v - Complex.I)/(v + Complex.I) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq h0]
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    change N7_4.cayley ((v - Complex.I)/(v + Complex.I)) = pt v
    rw [N7_4.cayley, if_neg h1]
    refine congrArg pt ?_
    have e1 : 1 + (v - Complex.I)/(v + Complex.I) = 2*v/(v + Complex.I) := by
      field_simp
      ring
    have e2 : 1 - (v - Complex.I)/(v + Complex.I) = 2*Complex.I/(v + Complex.I) := by
      field_simp
      ring
    unfold N7_4.cayleyℂ
    rw [e1, e2]
    field_simp

theorem toDisk_cayley (w : ℂ) : toDisk (N7_4.cayley w) = w := by
  by_cases h1 : w = 1
  · rw [N7_4.cayley, if_pos h1, h1]
    rfl
  · have h2 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    rw [N7_4.cayley, if_neg h1, toDisk_pt]
    have e1 : N7_4.cayleyℂ w - Complex.I = 2*Complex.I*w/(1 - w) := by
      unfold N7_4.cayleyℂ
      field_simp
      ring
    have e2 : N7_4.cayleyℂ w + Complex.I = 2*Complex.I/(1 - w) := by
      unfold N7_4.cayleyℂ
      field_simp
      ring
    rw [e1, e2]
    field_simp

theorem continuousOn_toDisk : ContinuousOn toDisk (closure half) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨N7_4.cayley '' (Metric.closedBall 0 1 ∩ t),
    ?_, ?_⟩
  · exact (((isCompact_closedBall (0 : ℂ) 1).inter_right ht).image_of_continuousOn
      (N7_4.continuousOn_cayley.mono inter_subset_left)).isClosed
  · ext x
    constructor
    · rintro ⟨hx, hxc⟩
      exact ⟨⟨toDisk x, ⟨toDisk_mem hxc, hx⟩, cayley_toDisk hxc⟩, hxc⟩
    · rintro ⟨⟨w, ⟨hw, hwt⟩, rfl⟩, hxc⟩
      exact ⟨show toDisk (N7_4.cayley w) ∈ t by rwa [toDisk_cayley], hxc⟩

theorem isBounded_toDisk {A : Set Sph} (hA : A ⊆ closure half) :
    Bornology.IsBounded (toDisk '' A) :=
  Metric.isBounded_closedBall.subset (image_subset_iff.2 fun _ hx => toDisk_mem (hA hx))

theorem diam_closure_disk (V : Set Sph) (hV : V ⊆ half) (A : Set Sph) (hA : A ⊆ closure V) :
    Metric.diam (toDisk '' A) ≤ Metric.diam (toDisk '' V) := by
  have hsub : closure V ⊆ closure half := closure_mono hV
  have h1 : toDisk '' closure V ⊆ closure (toDisk '' V) :=
    (continuousOn_toDisk.mono hsub).image_closure
  rw [← Metric.diam_closure (toDisk '' V)]
  exact Metric.diam_mono ((image_mono hA).trans h1)
    (isBounded_toDisk (hV.trans subset_closure)).closure

/-! ### Branches -/

theorem diskToHalf_mem {u : ℂ} (hu : u ∈ H) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    diskToHalf u (pt x) ∈ closure half := by
  change (if x = 1 then pole else pt ((u - x*star u)/(1-x))) ∈ closure half
  split_ifs with h1
  · exact N17_2Chart.pole_mem
  · rw [N29_5.closure_half]
    refine Or.inr ⟨_, ?_, rfl⟩
    have hu' : 0 < u.im := hu
    have h2 : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have e : ((u - x*star u)/(1-x)).im =
        u.im * (1 - Complex.normSq x) / Complex.normSq (1-x) := by
      rw [Complex.div_im, ← sub_div]
      congr 1
      simp [Complex.normSq_apply]
      ring
    change 0 ≤ ((u - x*star u)/(1-x)).im
    rw [e]
    refine div_nonneg (mul_nonneg hu'.le (sub_nonneg.2 ?_)) (Complex.normSq_nonneg _)
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg x]

theorem norm_tip_le {r : Radial} (hl : r.life = ⊤) (hv : r.valid) (t : ℝ≥0) : ‖r.tip t‖ ≤ 1 := by
  have h1 := N20_2.radialTip_mem_closure (hv.2 t (hl ▸ ENNReal.coe_lt_top))
  have h2 : radialDomain r.W t ⊆ D := by
    rintro z ⟨y, hy0, hyD, -⟩
    rw [← hy0]
    exact hyD ⟨le_rfl, t.coe_nonneg⟩
  have h3 := closure_mono h2 h1
  rw [D, closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right] at h3
  exact h3

theorem continuous_tip {r : Radial} (hl : r.life = ⊤) (hv : r.valid) : Continuous r.tip := by
  rw [← continuousOn_univ]
  refine hv.1.mono fun t _ => ?_
  show (t : ℝ≥0∞) < r.life
  rw [hl]
  exact ENNReal.coe_lt_top

theorem continuous_branch {u : ℂ} (hu : u ∈ H) {r : Radial} (hl : r.life = ⊤) (hv : r.valid) :
    Continuous fun t => diskToHalf u (pt (r.tip t)) :=
  (N59_2.diskToHalf_continuous hu).comp
    (OnePoint.continuous_coe.comp (continuous_tip hl hv))

theorem trace_piece_subset {u : ℂ} (hu : u ∈ H) {r : Radial} (hl : r.life = ⊤) (hv : r.valid)
    (s t : ℝ≥0) :
    (Curve.ofFun fun x => diskToHalf u (pt (r.tip (s+(t-s)*x.toNNReal)))).trace ⊆
      closure half := by
  have hc : Continuous fun x : ℝ => diskToHalf u (pt (r.tip (s+(t-s)*x.toNNReal))) :=
    (continuous_branch hu hl hv).comp
      (continuous_const.add (continuous_const.mul continuous_real_toNNReal))
  rw [N5_2.trace_ofFun hc.continuousOn]
  rintro _ ⟨x, -, rfl⟩
  exact diskToHalf_mem hu (norm_tip_le hl hv _)

theorem loop_in_half (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField) (hz : inHalf z)
    (hr : ∀ q, (radialTarget K w (z q) h).life = ⊤ ∧ (radialTarget K w (z q) h).valid)
    (l : Curve) (hl : l ∈ loopsAt K w i z h) : l.trace ⊆ closure half := by
  obtain ⟨a, -, hc⟩ := hl
  refine trace_subset_of_strict isClosed_closure hc.2.1 fun p hp => ?_
  obtain ⟨b, -, -, hpb⟩ := hc.2.2.2 p hp
  refine (trace_prefix_subset hpb).trans ?_
  have hu : z b.index ∈ H := hz.1.1 (mem_range_self _)
  exact trace_piece_subset hu (hr b.index).1 (hr b.index).2 _ _

theorem path_regular (K : ℝ) (w : Word) (z : SeedList) (h : HField) (hz : inHalf z) (q : ℕ)
    (hr : (radialTarget K w (z q) h).life = ⊤ ∧ (radialTarget K w (z q) h).valid ∧
      Tendsto (radialTarget K w (z q) h).tip atTop (𝓝 0)) :
    Continuous (diskPath K w z h q) ∧ ∃ c₀, Tendsto (diskPath K w z h q) atTop (𝓝 c₀) := by
  have hu : z q ∈ H := hz.1.1 (mem_range_self _)
  have hm : ∀ t, diskToHalf (z q) (pt ((radialTarget K w (z q) h).tip t)) ∈ closure half :=
    fun t => diskToHalf_mem hu (norm_tip_le hr.1 hr.2.1 t)
  refine ⟨continuousOn_toDisk.comp_continuous (continuous_branch hu hr.1 hr.2.1) hm,
    toDisk (diskToHalf (z q) (pt 0)), ?_⟩
  have h0 : diskToHalf (z q) (pt 0) ∈ closure half := diskToHalf_mem hu (by simp)
  have hlim : Tendsto (fun t => diskToHalf (z q) (pt ((radialTarget K w (z q) h).tip t))) atTop
      (𝓝 (diskToHalf (z q) (pt 0))) :=
    (((N59_2.diskToHalf_continuous hu).comp OnePoint.continuous_coe).tendsto
      0).comp hr.2.2
  exact (continuousOn_toDisk _ h0).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hm⟩)

/-! ### From the disk to the domain -/

theorem transport (U : Window) (x y : Sph) (f : SphereMap) (hf : StripChart f (onSphere U) x y)
    (hb : Bornology.IsBounded (points U)) (L : Set Curve) (hL : ∀ l ∈ L, l.trace ⊆ closure half)
    (hs : ∀ δ : ℝ, 0 < δ → {l ∈ L | δ ≤ Metric.diam (toDisk '' l.trace)}.Finite)
    (ε : ℝ) (hε : 0 < ε) :
    {c ∈ (fun l : Curve => l.map f) '' L | ε ≤ Metric.diam c.finiteTrace}.Finite := by
  have hfc : ContinuousOn f (closure half) := hf.1.1.2
  have hbij : BijOn f half (onSphere U) := hf.1.1.1.2.2.1
  have hclosed : IsClosed (pt '' closure (points U)) :=
    (hb.isCompact_closure.image OnePoint.continuous_coe).isClosed
  have himg : f '' closure half ⊆ pt '' closure (points U) := by
    refine hfc.image_closure.trans (closure_minimal ?_ hclosed)
    rw [hbij.image_eq]
    exact image_mono subset_closure
  set g : ℂ → ℂ := fun w => value (f (N7_4.cayley w)) with hg
  have hmem : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, pt (g w) = f (N7_4.cayley w) := by
    intro w hw
    obtain ⟨v, -, e⟩ := himg (mem_image_of_mem f (N7_4.cayley_mapsTo_closure hw))
    rw [hg]
    simp only [← e]
    rfl
  have hgc : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) := by
    refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 ?_
    exact (hfc.comp N7_4.continuousOn_cayley fun w hw => N7_4.cayley_mapsTo_closure hw).congr
      fun w hw => hmem w hw
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hgc) (ε/2) (half_pos hε)
  refine ((hs δ hδ).image fun l : Curve => l.map f).subset ?_
  rintro c ⟨⟨l, hl, rfl⟩, hlarge⟩
  refine ⟨l, ⟨hl, ?_⟩, rfl⟩
  by_contra hsmall
  push Not at hsmall
  have hlt := hL l hl
  have hrun : MapsTo l.run unitInterval (closure half) := fun t ht => hlt ⟨t, ht, rfl⟩
  have htr : (l.map f).trace = f '' l.trace := by
    show (Curve.ofFun (f ∘ l.run)).trace = _
    rw [N5_2.trace_ofFun (hfc.comp (N1_2.continuousOn_run l) hrun), image_comp]
    rfl
  have hfin : (l.map f).finiteTrace ⊆ g '' (toDisk '' l.trace) := by
    intro v hv
    have hv' : pt v ∈ f '' l.trace := htr ▸ hv
    obtain ⟨p, hp, e⟩ := hv'
    refine ⟨toDisk p, mem_image_of_mem _ hp, ?_⟩
    have h1 := hmem _ (toDisk_mem (hlt hp))
    rw [cayley_toDisk (hlt hp), e] at h1
    exact OnePoint.coe_injective h1
  have hle : Metric.diam (l.map f).finiteTrace ≤ ε/2 := by
    refine Metric.diam_le_of_forall_dist_le (half_pos hε).le fun a ha b hb' => ?_
    obtain ⟨a', ha', rfl⟩ := hfin ha
    obtain ⟨b', hb'', rfl⟩ := hfin hb'
    have hball : toDisk '' l.trace ⊆ Metric.closedBall (0 : ℂ) 1 :=
      image_subset_iff.2 fun _ hx => toDisk_mem (hlt hx)
    exact (hu _ (hball ha') _ (hball hb'')
      ((Metric.dist_le_diam_of_mem (isBounded_toDisk hlt) ha' hb'').trans_lt hsmall)).le
  linarith

/-! ### The two words -/

theorem bare_branching (K : ℝ) (hK : 4 < K) : Word.bare.branching K := by
  have h0 : ∀ s r, Word.bare.cum s r = 0 := by
    intro s r
    cases s <;> exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  refine ⟨⟨?_, fun s r _ => by rw [h0]; norm_num⟩, fun s r _ => by rw [h0]; linarith⟩
  rw [N7_1K.ordered_iff]
  simp [Word.bare]

theorem cle_branching (K : ℝ) (hK : 4 < K) : (cleWord K).branching K := by
  have h0 : ∀ s r, 0 ≤ r → -2 < (cleWord K).cum s r ∧ (cleWord K).cum s r < K-4 := by
    intro s r hr
    cases s
    · have e : (cleWord K).cum .left r = K-6 := by
        show (∑ _ : Fin 1, if |(0 : ℝ)| ≤ r then K-6 else 0) = K-6
        simp [hr]
      rw [e]
      constructor <;> linarith
    · have e : (cleWord K).cum .right r = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
      rw [e]
      constructor <;> linarith
  refine ⟨⟨?_, fun s r hr => (h0 s r hr).1⟩, fun s r hr => (h0 s r hr).2⟩
  rw [N7_1K.ordered_iff]
  simp [cleWord, Word.one, Side.select]

end IGBlueprint.Lib.N36_3
