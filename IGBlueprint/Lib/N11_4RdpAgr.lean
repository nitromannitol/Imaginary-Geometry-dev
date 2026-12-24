import IGBlueprint.Lib.N11_4RdpWnd
import IGBlueprint.Lib.N11_4RdlTop
import IGBlueprint.Lib.N11_4RdpDefs
import IGBlueprint.Lib.N27_3_Match

/-!
# Node 11.4: `AgreeStep`

`exists_sigma'`: the change of the boundary parameter for two pairs of shields which match in order. `agreeStep`: two pairs of shields
which match near the bottom have the same region there, with the same accesses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N11_4Rdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N11_4Rdl

local notation "I" => unitInterval

theorem strip_of {S : Shields} (hS : usable S) : StripChart (betweenChart S.1 S.2) (reg S) (pt 0) pole :=
  (N13_1Fin.btw_of_usable hS).emb.strip (N13_1Fin.btw_of_usable hS).zero

theorem bank_of {S : Shields} (hS : usable S) (s : Side) : bank (betweenChart S.1 S.2) s = (s.select S.1 S.2).openTrace := by
  cases s
  exacts [(N13_1Fin.btw_of_usable hS).left, (N13_1Fin.btw_of_usable hS).right]

theorem shield_of {S : Shields} (hS : usable S) (s : Side) : (s.select S.1 S.2).Simple ∧ halfChord (s.select S.1 S.2) := by
  cases s
  exacts [⟨hS.2.2.1, hS.1⟩, ⟨hS.2.2.2.1, hS.2.1⟩]

theorem inv_right {g : SphereMap} (hg : InjOn g (closure half)) {p : Sph} (hp : p ∈ closure half) :
    InverseOn g (closure half) (g p) = p := by
  obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (f := g) (K := closure half) ⟨p, hp, rfl⟩
  exact hg h1 hp h2

/-- **The change of the boundary parameter.** -/
theorem exists_sigma' {f g : SphereMap} {U V : Region} (hf : StripChart f U (pt 0) pole) (hg : StripChart g V (pt 0) pole)
    {c d : Side → Curve} (hc : ∀ s, (c s).Simple ∧ halfChord (c s)) (hd : ∀ s, (d s).Simple ∧ halfChord (d s))
    (bf : ∀ s, bank f s = (c s).openTrace) (bg : ∀ s, bank g s = (d s).openTrace) {Z : Region}
    (hm : ∀ s, OrderedMatch Z (c s) (d s)) :
    ∃ σ : ℝ → ℝ, Continuous σ ∧ (∀ l : Filter ℝ, Tendsto (fun x : ℝ => |x|) l atTop → Tendsto (fun x => |σ x|) l atTop) ∧
      ∀ x, f (realPt x) ∈ Z ∨ g (realPt (σ x)) ∈ Z → f (realPt x) = g (realPt (σ x)) := by
  choose u hu using hm
  let φ : Side → ℝ → ℝ := fun s t => (u s (projIcc 0 1 zero_le_one t) : ℝ)
  have φv : ∀ s t (ht : t ∈ I), φ s t = u s ⟨t, ht⟩ := fun s t ht => by simp only [φ, projIcc_of_mem _ ht]
  have φI : ∀ s t, φ s t ∈ I := fun s t => (u s _).2
  have φc : ∀ s, Continuous (φ s) := fun s => continuous_subtype_val.comp ((u s).continuous.comp continuous_projIcc)
  have φ0 : ∀ s, φ s 0 = 0 := fun s => by
    rw [φv s 0 ⟨le_rfl, zero_le_one⟩]
    exact congrArg Subtype.val (u s).map_bot
  have φ1 : ∀ s, φ s 1 = 1 := fun s => by
    rw [φv s 1 ⟨zero_le_one, le_rfl⟩]
    exact congrArg Subtype.val (u s).map_top
  have φlt : ∀ s t, t ∈ Ioo (0 : ℝ) 1 → φ s t ∈ Ioo (0 : ℝ) 1 := fun s t ht => by
    have hI := Ioo_subset_Icc_self ht
    have m : ∀ a b (ha : a ∈ I) (hb : b ∈ I), a < b → φ s a < φ s b := fun a b ha hb h => by
      rw [φv s a ha, φv s b hb]
      exact Subtype.coe_lt_coe.2 ((u s).strictMono (Subtype.mk_lt_mk.2 h))
    exact ⟨φ0 s ▸ m 0 t ⟨le_rfl, zero_le_one⟩ hI ht.1, φ1 s ▸ m t 1 hI ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have match' : ∀ s t, t ∈ I → (c s).run t ∈ Z ∨ (d s).run (φ s t) ∈ Z → (c s).run t = (d s).run (φ s t) := fun s t ht h => by
    have h1 := hu s ⟨t, ht⟩
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe, ← φv s t ht] at h1
    exact h1 h
  let Φ : Side → SphereMap := fun s z => (d s).run (φ s (Function.invFunOn (c s).run I z))
  have inv : ∀ s t, t ∈ I → Function.invFunOn (c s).run I ((c s).run t) = t := fun s t ht =>
    (hc s).1 (Function.invFunOn_mem ⟨t, ht, rfl⟩) ht (Function.invFunOn_eq ⟨t, ht, rfl⟩)
  have Φr : ∀ s t, t ∈ I → Φ s ((c s).run t) = (d s).run (φ s t) := fun s t ht => by
    show (d s).run (φ s (Function.invFunOn (c s).run I _)) = _
    rw [inv s t ht]
  have Φc : ∀ s, ContinuousOn (Φ s) (c s).trace := fun s =>
    (N11_3Fin.run_cont (d s)).comp ((φc s).comp_continuousOn (N27_3.continuousOn_invRun (hc s).1)) fun _ _ => φI s _
  have zc : ∀ s, (c s).run 0 = pt 0 := fun s => (hc s).2.1
  have zd : ∀ s, (d s).run 0 = pt 0 := fun s => (hd s).2.1
  have pc : ∀ s, (c s).run 1 = pole := fun s => (hc s).2.2.1
  have pd : ∀ s, (d s).run 1 = pole := fun s => (hd s).2.2.1
  have Φz : ∀ s, Φ s (pt 0) = pt 0 := fun s => by rw [← zc s, Φr s 0 ⟨le_rfl, zero_le_one⟩, φ0, zd, zc]
  have Φp : ∀ s, Φ s pole = pole := fun s => by rw [← pc s, Φr s 1 ⟨zero_le_one, le_rfl⟩, φ1, pd, pc]
  have key : ∀ x : ℝ, ∃ y : ℝ, ∀ s : Side, 0 ≤ s.sign * x → g (realPt y) = Φ s (f (realPt x)) := by
    intro x
    by_cases hx : x = 0
    · subst hx
      exact ⟨0, fun s _ => by rw [N7_3Fin.realPt_zero, hf.1.2.1, hg.1.2.1, Φz]⟩
    · obtain ⟨s, hs⟩ := sign_pos_or hx
      obtain ⟨t, ht, e⟩ : f (realPt x) ∈ (c s).openTrace := bf s ▸ ⟨_, ⟨x, hs, rfl⟩, rfl⟩
      obtain ⟨_, ⟨y, -, rfl⟩, e'⟩ : (d s).run (φ s t) ∈ bank g s := bg s ▸ mem_image_of_mem _ (φlt s t ht)
      refine ⟨y, fun s' hs' => ?_⟩
      have : s' = s := by
        have h0 := lt_of_le_of_ne hs' (Ne.symm (mul_ne_zero (by cases s' <;> simp [Side.sign]) hx))
        cases s <;> cases s' <;> first | rfl | (simp only [Side.sign] at hs h0; linarith)
      rw [this, ← e, Φr s t (Ioo_subset_Icc_self ht)]
      exact e'
  choose σ hσ using key
  have mem : ∀ (s : Side) (x : ℝ), 0 ≤ s.sign * x → f (realPt x) ∈ (c s).trace := fun s x hx => by
    rcases hx.eq_or_lt with h | h
    · have h0 : x = 0 := (mul_eq_zero.1 h.symm).resolve_left (by cases s <;> simp [Side.sign])
      rw [h0, N7_3Fin.realPt_zero, hf.1.2.1]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, zc s⟩
    · have h1 : f (realPt x) ∈ (c s).openTrace := bf s ▸ ⟨_, ⟨x, h, rfl⟩, rfl⟩
      exact image_mono Ioo_subset_Icc_self h1
  let K : Side → Set Sph := fun s => {z | z ∈ closure half ∧ f z ∈ (c s).trace ∧ Φ s (f z) ∈ g '' closure half}
  let w : Side → SphereMap := fun s z => InverseOn g (closure half) (Φ s (f z))
  have hinv : ContinuousOn (InverseOn g (closure half)) (g '' closure half) :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hg.1.1.2 hg.2
  have wc : ∀ s, ContinuousOn (w s) (K s) := fun s =>
    hinv.comp ((Φc s).comp (hf.1.1.2.mono fun z hz => hz.1) fun z hz => hz.2.1) fun z hz => hz.2.2
  have mK : ∀ (s : Side) (x : ℝ), 0 ≤ s.sign * x → realPt x ∈ K s := fun s x hx =>
    ⟨N7_3Fin.realPt_mem x, mem s x hx, by rw [← hσ x s hx]; exact ⟨_, N7_3Fin.realPt_mem _, rfl⟩⟩
  have wv : ∀ (s : Side) (x : ℝ), 0 ≤ s.sign * x → w s (realPt x) = realPt (σ x) := fun s x hx => by
    show InverseOn g (closure half) (Φ s (f (realPt x))) = _
    rw [← hσ x s hx, inv_right hg.2 (N7_3Fin.realPt_mem _)]
  have pK : ∀ s, pole ∈ K s ∧ w s pole = pole := fun s => by
    have h1 : Φ s (f pole) = g pole := by rw [hf.1.2.2, Φp, hg.1.2.2]
    refine ⟨⟨N17_2Chart.pole_mem, ?_, h1 ▸ ⟨_, N17_2Chart.pole_mem, rfl⟩⟩, ?_⟩
    · rw [hf.1.2.2, ← pc s]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    · show InverseOn g (closure half) (Φ s (f pole)) = _
      rw [h1, inv_right hg.2 N17_2Chart.pole_mem]
  have cover : ∀ x : ℝ, 0 ≤ Side.left.sign * x ∨ 0 ≤ Side.right.sign * x := fun x => by
    simp only [Side.sign]
    rcases le_total 0 x with h | h
    · right; linarith
    · left; linarith
  have closed : ∀ s : Side, IsClosed {x : ℝ | 0 ≤ s.sign * x} := fun s => isClosed_le continuous_const (continuous_const.mul continuous_id)
  refine ⟨σ, N14_1.isEmbedding_realPt.continuous_iff.2 ?_, fun l hl => ?_, fun x h => ?_⟩
  · have h1 : ∀ s : Side, ContinuousOn (fun x => realPt (σ x)) {x : ℝ | 0 ≤ s.sign * x} := fun s =>
      ((wc s).comp N14_1.isEmbedding_realPt.continuous.continuousOn fun x hx => mK s x hx).congr fun x hx => (wv s x hx).symm
    have h2 := (h1 .left).union_of_isClosed (h1 .right) (closed .left) (closed .right)
    rw [show {x : ℝ | 0 ≤ Side.left.sign * x} ∪ {x : ℝ | 0 ≤ Side.right.sign * x} = univ from eq_univ_of_forall cover] at h2
    exact continuousOn_univ.1 h2
  · have h1 : ∀ s : Side, Tendsto (fun x => pt (σ x : ℂ)) (l ⊓ 𝓟 {x : ℝ | 0 ≤ s.sign * x}) (𝓝 pole) := fun s => by
      have h2 : Tendsto realPt (l ⊓ 𝓟 {x : ℝ | 0 ≤ s.sign * x}) (𝓝[K s] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_realPt hl).mono_left inf_le_left, ?_⟩
        exact (eventually_inf_principal.2 (.of_forall fun x hx => mK s x hx))
      have h3 := ((wc s) pole (pK s).1).tendsto.comp h2
      rw [(pK s).2] at h3
      refine h3.congr' ?_
      exact eventually_inf_principal.2 (.of_forall fun x hx => wv s x hx)
    have h2 := (h1 .left).sup (h1 .right)
    rw [← inf_sup_left, sup_principal, show {x : ℝ | 0 ≤ Side.left.sign * x} ∪ {x : ℝ | 0 ≤ Side.right.sign * x} = univ from
      eq_univ_of_forall cover, principal_univ, inf_top_eq] at h2
    have h4 := tendsto_norm_cobounded_atTop.comp (tendsto_coe_cobounded h2)
    simpa [Function.comp_def] using h4
  · obtain ⟨s, hs⟩ : ∃ s : Side, 0 ≤ s.sign * x := (cover x).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨t, ht, e⟩ := mem s x hs
    have e2 := hσ x s hs
    rw [← e, Φr s t ht] at e2
    rw [e2, ← e] at h ⊢
    exact match' s t ht h

theorem mem_near_pt {h : ℝ} {w : ℂ} : pt w ∈ End.bottom.near h ↔ ‖w‖ < Real.exp (-h) := by
  show (pt w = pt 0 ∨ (pt w ≠ pole ∧ Real.log ‖w‖ < -h)) ↔ _
  constructor
  · rintro (h1 | ⟨-, h1⟩)
    · rw [OnePoint.coe_injective h1, norm_zero]; exact Real.exp_pos _
    · by_cases h0 : w = 0
      · rw [h0, norm_zero]; exact Real.exp_pos _
      · exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).1 h1
  · intro h1
    by_cases h0 : w = 0
    · exact Or.inl (by rw [h0])
    · exact Or.inr ⟨OnePoint.coe_ne_infty _, (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)).2 h1⟩

theorem pole_far (h : ℝ) : pole ∉ End.bottom.near h := by
  rintro (h1 | h1)
  · exact OnePoint.infty_ne_coe _ h1
  · exact h1.1 rfl

/-- Matched curves have the same points in the window. -/
theorem trace_match {Z : Region} {c d : Curve} (h : OrderedMatch Z c d) {q : Sph} (hq : q ∈ d.trace) (hZ : q ∈ Z) : q ∈ c.trace := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨t, ht, rfl⟩ := hq
  have h1 := hu (u.symm ⟨t, ht⟩)
  rw [OrderIso.apply_symm_apply, ← N17_2Chart.run_coe d] at h1
  rw [← h1 (Or.inr hZ)]
  exact N17_2Chart.rep_mem_trace c _

theorem match_symm {Z : Region} {c d : Curve} (h : OrderedMatch Z c d) : OrderedMatch Z d c := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u.symm, fun t ht => ?_⟩
  have h1 := hu (u.symm t)
  rw [OrderIso.apply_symm_apply] at h1
  exact (h1 ht.symm).symm

section
variable {S S' : Shields} {h : ℝ}

/-- **The region near the bottom.** -/
theorem reg_agree (hS : usable S) (hS' : usable S')
    (hm : ∀ t : Side, OrderedMatch (End.bottom.near h) (t.select S.1 S.2) (t.select S'.1 S'.2)) {q : Sph} (hq : q ∈ reg S)
    (hZ : q ∈ End.bottom.near h) : q ∈ reg S' := by
  by_contra hn
  have hf := strip_of hS
  have hg := strip_of hS'
  have qoff : q ∉ pair S' := fun k => by
    refine disjoint_left.1 (reg_off hS) hq ?_
    rcases k with k | k
    · exact Or.inl (trace_match (hm .left) k hZ)
    · exact Or.inr (trace_match (hm .right) k hZ)
  have cl : ∀ {T : Shields}, usable T → betweenChart T.1 T.2 '' closure half ⊆ closure (reg T) := fun hT => (strip_of hT).1.1.2.image_closure
  have qg : q ∉ betweenChart S'.1 S'.2 '' closure half := fun k => (closure_reg hS' (cl hS' k)).elim hn qoff
  obtain ⟨σ, s1, s2, s3⟩ := exists_sigma' hf hg (shield_of hS) (shield_of hS') (bank_of hS) (bank_of hS') hm
  have hr := Real.exp_pos (-h)
  set l : ℂ := -((Real.exp (-h) / 2 : ℝ) : ℂ) * Complex.I with hl
  have ln : ‖l‖ < Real.exp (-h) := by
    rw [hl, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have lo : pt l ∉ closure half := fun k => by
    rcases N1_1.mem_cl_cases k with k | ⟨z, hz, k⟩
    · exact OnePoint.coe_ne_infty _ k
    · rw [← OnePoint.coe_injective k, hl] at hz
      rw [Complex.mul_I_im, Complex.neg_re, Complex.ofReal_re] at hz
      linarith
  have loff : ∀ {T : Shields}, usable T → pt l ∉ betweenChart T.1 T.2 '' closure half := fun hT k => lo (closure_mono (reg_half hT) (cl hT k))
  have hpU : ∀ {T : Shields}, usable T → pole ∉ reg T := fun hT k => by
    obtain ⟨z, -, e⟩ := reg_half hT k
    exact OnePoint.coe_ne_infty _ e
  have val : ∀ {T : Shields}, usable T → ∀ x : ℝ, betweenChart T.1 T.2 (realPt x) = pt (localCoord (betweenChart T.1 T.2) x) :=
    fun hT x => (N17_2Chart.pt_value (ne_pole (strip_of hT) (z := (x : ℂ)) (by simp))).symm
  induction q using OnePoint.rec with
  | infty => exact hpU hS hq
  | coe p =>
    refine no_split hf hg (hpU hS) s1 s2 (r := Real.exp (-h)) (fun x hx => ?_) (mem_near_pt.1 hZ) ln hq qg (loff hS) (loff hS')
    have h1 := s3 x
    rw [val hS, val hS', mem_near_pt, mem_near_pt] at h1
    exact OnePoint.coe_injective (h1 hx)

theorem ray_of {u : Sph} (hu : u ∈ closure half \ half) : u = pole ∨ u = pt 0 ∨ ∃ s : Side, u ∈ s.physicalRay := by
  rcases N7_3.closure_half_cases .left hu.1 with h | h | ⟨z, hz, h⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd (h ▸ ⟨z, hz, rfl⟩) hu.2
  · exact Or.inr (Or.inr ⟨_, h⟩)
  · exact Or.inr (Or.inr ⟨_, h⟩)

/-- **The accesses near the bottom.** -/
theorem access_agree (hS : usable S) (hS' : usable S')
    (hm : ∀ t : Side, OrderedMatch (End.bottom.near h) (t.select S.1 S.2) (t.select S'.1 S'.2)) (α β : ℝ) {u : Sph}
    (hu : u ∈ closure half \ half) (hZ : betweenChart S.1 S.2 u ∈ End.bottom.near h) :
    (R11w.Crl.between α β S).matchesAt (R11w.Crl.between α β S') u := by
  have hf := strip_of hS
  have hg := strip_of hS'
  have half_real : ∀ x : ℝ, realPt x ∉ half := fun x => N15_1.pt_notMem_half (z := (x : ℂ)) (by simp)
  obtain ⟨v, hv, e, hr⟩ : ∃ v ∈ closure half \ half, betweenChart S.1 S.2 u = betweenChart S'.1 S'.2 v ∧
      (R11w.Crl.between α β S).sameReading (R11w.Crl.between α β S') u v := by
    rcases ray_of hu with rfl | rfl | ⟨s, hs⟩
    · rw [hf.1.2.2] at hZ
      exact absurd hZ (pole_far h)
    · exact ⟨pt 0, hu, by rw [hf.1.2.1, hg.1.2.1], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · have h1 : betweenChart S.1 S.2 u ∈ (s.select S.1 S.2).openTrace := bank_of hS s ▸ mem_image_of_mem _ hs
      have h2 := trace_match (match_symm (hm s)) (image_mono Ioo_subset_Icc_self h1) hZ
      obtain ⟨x, hx, rfl⟩ := hs
      have h3 : betweenChart S.1 S.2 (realPt x) ∈ (s.select S'.1 S'.2).openTrace := by
        obtain ⟨-, a1, a2, -⟩ := shield_of hS' s
        rcases trace_split _ h2 with k | k | k
        · exact k
        · rw [a1, ← hf.1.2.1] at k
          have h4 := hf.2 (N7_3Fin.realPt_mem x) N17_2Chart.pt_zero_mem k
          have h5 : x = 0 := by exact_mod_cast (OnePoint.coe_injective h4 : (x : ℂ) = 0)
          have h6 : (0 : ℝ) < s.sign * x := hx
          rw [h5, mul_zero] at h6
          exact absurd h6 (lt_irrefl _)
        · rw [a2] at k
          exact absurd (k ▸ hZ) (pole_far h)
      rw [← bank_of hS' s] at h3
      obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := h3
      refine ⟨realPt y, ⟨N7_3Fin.realPt_mem y, half_real y⟩, e.symm, Or.inr (Or.inr ⟨s, x, hx, y, hy, rfl, rfl, ?_⟩)⟩
      show (Word.adjacent α β).cum s |x| = (Word.adjacent α β).cum s |y|
      rw [R11w.Crl.adjacent_cum _ _ _ (abs_nonneg _), R11w.Crl.adjacent_cum _ _ _ (abs_nonneg _)]
  refine ⟨v, hv, e, hr, ?_⟩
  show Tendsto (InverseOn (betweenChart S'.1 S'.2) half ∘ betweenChart S.1 S.2) _ _
  have hinv := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hg.1.1.2 hg.2
  have h1 : Tendsto (betweenChart S.1 S.2) (𝓝[half] u) (𝓝 (betweenChart S.1 S.2 u)) :=
    ((hf.1.1.2 u hu.1).mono subset_closure).tendsto
  have h2 : ∀ᶠ z in 𝓝[half] u, betweenChart S.1 S.2 z ∈ reg S' := by
    filter_upwards [h1.eventually ((N10_9Fin.isOpen_near .bottom h).mem_nhds hZ), self_mem_nhdsWithin] with z h3 h4
    exact reg_agree hS hS' hm ⟨z, h4, rfl⟩ h3
  have h3 := (hinv _ ⟨v, hv.1, rfl⟩).tendsto
  rw [inv_right hg.2 hv.1, ← e] at h3
  have h4 : Tendsto (betweenChart S.1 S.2) (𝓝[half] u) (𝓝[betweenChart S'.1 S'.2 '' closure half] (betweenChart S.1 S.2 u)) :=
    tendsto_nhdsWithin_iff.2 ⟨h1, h2.mono fun z hz => image_mono subset_closure hz⟩
  refine (h3.comp h4).congr' ?_
  filter_upwards [h2] with z hz
  obtain ⟨y, hy, e2⟩ := hz
  obtain ⟨k1, k2⟩ := N14_1.inverseOn_spec (f := betweenChart S'.1 S'.2) (K := half) ⟨y, hy, rfl⟩
  show InverseOn _ _ (betweenChart S.1 S.2 z) = InverseOn _ _ (betweenChart S.1 S.2 z)
  rw [← e2, inv_right hg.2 (subset_closure hy)]
  exact (hg.2 (subset_closure k1) (subset_closure hy) k2).symm

end

/-- **`AgreeStep`.** -/
theorem agreeStep : AgreeStep := fun S S' hS hS' h hm α β =>
  ⟨Subset.antisymm (fun _ hq => ⟨reg_agree hS hS' hm hq.1 hq.2, hq.2⟩)
    (fun _ hq => ⟨reg_agree hS' hS (fun t => match_symm (hm t)) hq.1 hq.2, hq.2⟩),
    fun _ hu hZ => access_agree hS hS' hm α β hu hZ, fun _ hu hZ => access_agree hS' hS (fun t => match_symm (hm t)) α β hu hZ⟩

end IGBlueprint.Lib.N11_4Rdp
