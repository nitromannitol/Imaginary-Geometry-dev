import IGBlueprint.Lib.N10_9CtFinFlat

/-!
# Node 10.9, step S6: crosscuts between two shields

`bank_order`: a chart runs along its bank in the order of the bank curve. `short_arc`: at each level there is a level
arc between the two shields with no shield in between. `cut_btw`: this arc crosses the middle path, so it lies in the
region between the shields and is the image of a crosscut.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N10_9Fin
open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_4Fin (GP rd Btw)
open IGBlueprint.Lib.N9_3Fin (Shield trace_split)
open IGBlueprint.Lib.N10_8Fin (Wc tr not_high_low not_low_high high_mono low_mono)
open IGBlueprint.Lib.N7_3Fin (Emb realPt_mem realPt_zero realPt_inj sign_sq realPt_not_half start_mem finish_mem)
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- **A chart runs along its bank in the order of the bank curve.** -/
theorem bank_order {f : SphereMap} (hf : Emb f) (h0 : f (pt 0) = pt 0) {C : Curve} (hC : halfChord C)
    (hs : C.Simple) {s : Side} (hb : bank f s = C.openTrace) {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    ∃ t u : unitInterval, t ≤ u ∧ C.rep t = f (realPt (s.sign * y)) ∧ C.rep u = f (realPt (s.sign * z)) := by
  have hray : ∀ y, 0 < y → realPt (s.sign * y) ∈ s.physicalRay := fun y hy =>
    ⟨_, by show 0 < s.sign * (s.sign * y); rwa [← mul_assoc, sign_sq, one_mul], rfl⟩
  have time : ∀ y, 0 < y → ∃ t ∈ Ioo (0 : ℝ) 1, C.run t = f (realPt (s.sign * y)) := fun y hy =>
    hb.subset ⟨_, hray y hy, rfl⟩
  obtain ⟨t, ht, et⟩ := time y hy
  obtain ⟨u, hu, eu⟩ := time z (hy.trans_le hyz)
  have hle : t ≤ u := by
    by_contra hn
    rw [not_le] at hn
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    set j := InverseOn f (closure half) with hj
    have hjc : ContinuousOn j (f '' closure half) := N14_1.continuousOn_inverseOn hK hf.cont hf.inj
    have hjg : ∀ q ∈ closure half, j (f q) = q := fun q hq =>
      hf.inj (N14_1.inverseOn_spec ⟨q, hq, rfl⟩).1 hq (N14_1.inverseOn_spec ⟨q, hq, rfl⟩).2
    -- points of the curve before `u` come from the wall
    have hw : ∀ v ∈ Icc 0 u, ∃ x : ℝ, 0 ≤ s.sign * x ∧ C.run v = f (realPt x) := fun v hv => by
      rcases hv.1.eq_or_lt with rfl | h1
      · exact ⟨0, by simp, by rw [realPt_zero, h0]; exact hC.1⟩
      · obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hb.superset ⟨v, ⟨h1, hv.2.trans_lt hu.2⟩, rfl⟩
        exact ⟨x, le_of_lt hx, e.symm⟩
    have hjp : ∀ v ∈ Icc 0 u, j (C.run v) ≠ pole := fun v hv => by
      obtain ⟨x, -, e⟩ := hw v hv
      rw [e, hjg _ (realPt_mem x)]; exact OnePoint.coe_ne_infty _
    have hjr : ContinuousOn (fun v => j (C.run v)) (Icc 0 u) :=
      hjc.comp (N1_2.continuousOn_run C |>.mono fun v hv => ⟨hv.1, hv.2.trans hu.2.le⟩) fun v hv => by
        obtain ⟨x, -, e⟩ := hw v hv
        exact ⟨_, realPt_mem x, e.symm⟩
    have hg : ContinuousOn (fun v => s.sign * (value (j (C.run v))).re) (Icc 0 u) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        ((Wc.value_cont (K := (fun v => j (C.run v)) '' Icc 0 u)
          (by rintro ⟨v, hv, e⟩; exact hjp v hv e)).comp hjr fun v hv => ⟨v, hv, rfl⟩))
    have val : ∀ x : ℝ, (value (j (f (realPt x)))).re = x := fun x => by
      rw [hjg _ (realPt_mem x)]; exact Complex.ofReal_re x
    have e0 : s.sign * (value (j (C.run 0))).re = 0 := by
      rw [show C.run 0 = f (realPt 0) by rw [realPt_zero, h0]; exact hC.1, val, mul_zero]
    have e1 : s.sign * (value (j (C.run u))).re = z := by
      rw [eu, val, ← mul_assoc, sign_sq, one_mul]
    obtain ⟨v, hv, ev⟩ := intermediate_value_Icc hu.1.le hg
      (show y ∈ Icc _ _ by simp only [e0, e1]; exact ⟨hy.le, hyz⟩)
    obtain ⟨x, -, e⟩ := hw v hv
    have ev' : s.sign * x = y := by rw [← ev]; simp only [e, val]
    have hxy : s.sign * y = x := by rw [← ev', ← mul_assoc, sign_sq, one_mul]
    have h1 : C.run v = C.run t := by rw [e, et, hxy]
    have h2 := hs ⟨hv.1, hv.2.trans hu.2.le⟩ ⟨ht.1.le, ht.2.le⟩ h1
    linarith [hv.2]
  refine ⟨⟨t, ht.1.le, ht.2.le⟩, ⟨u, hu.1.le, hu.2.le⟩, hle, ?_, ?_⟩
  · rw [← N17_2Chart.run_coe]; exact et
  · rw [← N17_2Chart.run_coe]; exact eu

/-- The interval between two disjoint compact sets of reals: ends in the two sets and nothing in between. -/
theorem gap {A : Side → Set ℝ} (hc : ∀ s, IsCompact (A s)) (hn : ∀ s, (A s).Nonempty)
    (hd : ∀ x, x ∈ A .left → x ∉ A .right) :
    ∃ (σ : Side) (a b : ℝ), a < b ∧ a ∈ A σ ∧ b ∈ A σ.opp ∧ ∀ θ ∈ Ioo a b, ∀ τ, θ ∉ A τ := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hm⟩ := ((hc .left).prod (hc .right)).exists_isMinOn ((hn .left).prod (hn .right))
    (f := fun p : ℝ × ℝ => |p.1 - p.2|) (by fun_prop)
  have hmin : ∀ x' ∈ A .left, ∀ y' ∈ A .right, |x - y| ≤ |x' - y'| := fun x' h y' h' =>
    hm (show (x', y') ∈ A .left ×ˢ A .right from ⟨h, h'⟩)
  have hne : x ≠ y := fun e => hd x hx (e ▸ hy)
  rcases hne.lt_or_gt with h | h
  · refine ⟨.left, x, y, h, hx, hy, fun θ hθ τ hτ => ?_⟩
    cases τ
    · have := hmin θ hτ y hy
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith [hθ.2])] at this
      linarith [hθ.1]
    · have := hmin x hx θ hτ
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith [hθ.1])] at this
      linarith [hθ.2]
  · refine ⟨.right, y, x, h, hy, hx, fun θ hθ τ hτ => ?_⟩
    cases τ
    · have := hmin θ hτ y hy
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hθ.1])] at this
      linarith [hθ.2]
    · have := hmin x hx θ hτ
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith [hθ.2])] at this
      linarith [hθ.1]

/-- A point of a chord on a level is an inner point. -/
theorem open_of_level {C : Curve} (hC : halfChord C) {p : Sph} (hp : p ∈ C.trace) {ℓ : ℝ} (hl : p ∈ atLevel ℓ) :
    p ∈ C.openTrace := by
  rcases trace_split C hp with h | h | h
  · exact h
  · exact absurd (Or.inl (h.trans hC.1)) hl.2
  · exact absurd (Or.inl (h.trans hC.2.1)) hl.1

/-- A chord meets each level. -/
theorem chord_level {C : Curve} (hC : halfChord C) (ℓ : ℝ) : ∃ p ∈ C.trace, p ∈ atLevel ℓ := by
  obtain ⟨t, ht, h⟩ := hit_level (ℓ := ℓ) zero_le_one (N1_2.continuousOn_run C)
    (Or.inr ⟨Or.inl hC.1, Or.inl hC.2.1⟩)
  exact ⟨_, ⟨t, Ioo_subset_Icc_self ht, rfl⟩, h⟩

/-- **A crosscut of the region between two shields at a level.** -/
theorem btw_arc {M : Curve} {Z : Shields} (hZ : (M, Z) ∈ GP) {f : SphereMap} (hf : Btw Z.1 Z.2 f) (ℓ : ℝ) :
    ∃ γ c, Wc γ c ∧ ∀ p ∈ tr γ, f p ∈ atLevel ℓ := by
  have hM : Middle M := hZ.1.1
  have hΦ : Zp f := hf.emb.cht.zp
  set C : Side → Curve := fun σ => σ.select Z.1 Z.2 with hCd
  have sh : ∀ σ, Shield σ M (C σ) := by rintro (_ | _); exacts [hZ.1.2, hZ.2.2]
  have bk : ∀ σ, bank f σ = (C σ).openTrace := by rintro (_ | _); exacts [hf.left, hf.right]
  have hray : ∀ σ : Side, σ.physicalRay ⊆ closure half := fun σ => subset_closure.trans (N5_2Fin.ray_closure_half σ)
  have back : ∀ σ, ∀ p ∈ closure half, f p ∈ (C σ).trace → f p ∈ atLevel ℓ → p ∈ σ.physicalRay :=
    fun σ p hp h hl => by
      obtain ⟨q, hq, e⟩ := (bk σ).superset (open_of_level (sh σ).chord h hl)
      exact hf.emb.inj (hray σ hq) hp e ▸ hq
  set A : Side → Set ℝ := fun σ => Icc 0 π ∩ arc .right ℓ ⁻¹' (C σ).trace with hA
  obtain ⟨σ, a, b, hab, haA, hbA, hno⟩ := gap (A := A)
    (fun σ => isCompact_Icc.inter_right ((N9_8.isClosed_trace _).preimage (continuous_arc _ ℓ)))
    (fun σ => by
      obtain ⟨p, hp, hl⟩ := chord_level (sh σ).chord ℓ
      obtain ⟨θ, hθ, e⟩ := arc_surj .right ((sh σ).chord.2.2 hp) hl
      exact ⟨θ, hθ, by show arc .right ℓ θ ∈ (C σ).trace; rw [e]; exact hp⟩)
    (fun x h1 h2 => by
      have hl := arc_level .right ℓ x
      obtain ⟨p, hp, e1⟩ := (bk .left).superset (open_of_level (sh .left).chord h1.2 hl)
      obtain ⟨q, hq, e2⟩ := (bk .right).superset (open_of_level (sh .right).chord h2.2 hl)
      exact rays_disj hp (hf.emb.inj (hray _ hp) (hray _ hq) (e1.trans e2.symm) ▸ hq))
  have hsub : ∀ θ ∈ Ioo a b, θ ∈ Ioo 0 π := fun θ h => ⟨haA.1.1.trans_lt h.1, h.2.trans_le hbA.1.2⟩
  set T : Set Sph := arc .right ℓ '' Ioo a b with hT
  have hTh : T ⊆ half := by rintro _ ⟨θ, h, rfl⟩; exact arc_half _ ℓ (hsub θ h)
  have hTc : IsPreconnected T := isPreconnected_Ioo.image _ (continuous_arc _ ℓ).continuousOn
  have hcl : ∀ θ ∈ Icc a b, arc .right ℓ θ ∈ closure T := fun θ h => by
    rw [← closure_Ioo hab.ne] at h
    exact image_closure_subset_closure_image (continuous_arc _ ℓ) ⟨θ, h, rfl⟩
  -- the arc crosses the middle path
  have hm : (T ∩ f '' half).Nonempty := by
    by_contra hn
    have hTM : Disjoint T M.trace := disjoint_left.2 fun p hp hpM => by
      obtain ⟨θ, h, rfl⟩ := hp
      exact hn ⟨_, ⟨θ, h, rfl⟩, N9_4Fin.mid_sub hM hZ.1.2 hZ.2.2 hf
        (open_of_level hM.1 hpM (arc_level _ ℓ θ))⟩
    obtain ⟨θ, hθ⟩ := exists_between hab
    have hp : arc .right ℓ θ ∈ T := ⟨θ, hθ, rfl⟩
    obtain ⟨τ, hτ⟩ := N13_3Fin.mid_cover hM (hTh hp) (disjoint_left.1 hTM hp)
    have hS := N12_1Fin.middle_side hM τ
    have h1 := N12_1Fin.side1_meet hS hTh hTc hTM ⟨_, hp, hτ⟩
    rw [hS.image] at h1
    -- the end on the other shield
    obtain ⟨θ', hθ', hC'⟩ : ∃ θ' ∈ Icc a b, arc .right ℓ θ' ∈ (C τ.opp).trace := by
      rcases N12_1Fin.side_cases σ τ with rfl | rfl
      · exact ⟨b, ⟨hab.le, le_rfl⟩, hbA.2⟩
      · rw [N12_1Fin.opp_opp]; exact ⟨a, ⟨le_rfl, hab.le⟩, haA.2⟩
    have h2 := N9_3Fin.pockets_meet hM τ (closure_mono h1 (hcl θ' hθ')) ((sh τ.opp).sub hC')
    exact disjoint_left.1 (sh τ.opp).disj hC' (open_of_level hM.1 h2 (arc_level _ ℓ θ'))
  have hin : T ⊆ f '' half := by
    refine absorb hΦ hTc (fun q hq hqT => ?_) hm
    have h1 : f q ∈ Z.1.trace ∪ Z.2.trace := (hf.rim (sh .left).chord (sh .right).chord).subset ⟨q, hq, rfl⟩
    obtain ⟨θ, h, e⟩ := hqT
    rw [← e] at h1
    rcases h1 with h1 | h1
    · exact hno θ h .left ⟨Ioo_subset_Icc_self (hsub θ h), h1⟩
    · exact hno θ h .right ⟨Ioo_subset_Icc_self (hsub θ h), h1⟩
  exact mk_cut hΦ (σ := σ) hab haA.1.1 hbA.1.2 (fun θ h => hin ⟨θ, h, rfl⟩)
    (fun p hp e => back σ p hp (e ▸ haA.2) (e ▸ arc_level _ ℓ a))
    (fun p hp e => back σ.opp p hp (e ▸ hbA.2) (e ▸ arc_level _ ℓ b))

/-- **A crosscut between two shields, one of which does not return.** -/
theorem cut_btw {M : Curve} {Z : Shields} (hZ : (M, Z) ∈ GP) {f : SphereMap} (hf : Btw Z.1 Z.2 f) (s : Side)
    {β ℓ : ℝ} (hβ : 0 ≤ β) (h1 : ¬ Occ (s.select Z.1 Z.2).rep (Rt (ℓ + β / 2 + 1 / 8) (β / 2)))
    (h2 : ¬ Occ (s.select Z.1 Z.2).rep (Rt (ℓ - β / 2 - 1 / 8) (β / 2))) : HasCut f β ℓ := by
  obtain ⟨γ, c, hw, hl⟩ := btw_arc hZ hf ℓ
  have sh : Shield s M (s.select Z.1 Z.2) := by cases s; exacts [hZ.1.2, hZ.2.2]
  have bk : bank f s = (s.select Z.1 Z.2).openTrace := by cases s; exacts [hf.left, hf.right]
  have hc := hl _ (hw.end_mem s)
  refine ⟨γ, c, hw, hl, ?_, ?_, ⟨s, fun y hy => ?_⟩, ⟨s, fun y hy0 hy => ?_⟩⟩
  · rw [hf.zero]; exact Or.inl rfl
  · rw [hf.emb.inf]; exact Or.inl rfl
  · by_contra hn
    obtain ⟨t, u, htu, e1, e2⟩ := bank_order hf.emb hf.zero sh.chord sh.simple bk (hw.pos s) hy
    refine h2 ⟨t, t, u, le_rfl, htu, ?_, ?_⟩
    · show high _ (Curve.rep _ t)
      rw [e1]; exact high_of_level (by linarith) hc
    · show low _ (Curve.rep _ u)
      rw [e2]; exact not_high_low (by linarith) hn
  · by_contra hn
    obtain ⟨t, u, htu, e1, e2⟩ := bank_order hf.emb hf.zero sh.chord sh.simple bk hy0 hy
    refine h1 ⟨t, t, u, le_rfl, htu, ?_, ?_⟩
    · show high _ (Curve.rep _ t)
      rw [e1]; exact not_low_high (by linarith) hn
    · show low _ (Curve.rep _ u)
      rw [e2]; exact low_of_level (by linarith) hc

end IGBlueprint.Lib.N10_9Fin
