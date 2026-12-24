import IGBlueprint.Lib.N34_4TwoWalls
import IGBlueprint.Lib.N29_5Jordan
import IGBlueprint.Lib.N29_5Access
import IGBlueprint.Lib.N30_1SphereCrosscut
import IGBlueprint.Lib.N30_1Chart
import IGBlueprint.Lib.N77_4DeformGlue

/-! Node 77.4, the deformation: the centre arc of a gap. Between two walls, the upper wall from one
contact to a later one is replaced by an arc that runs through the same contacts and otherwise
strictly inside the gap. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N34_4
open InteractingSLE.Foundations.ThetaCurve (arc arcInt IsArcFrom)
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N77_4

open IGBlueprint

/-- A bounded open set of the plane lies in every convex set that contains its frontier. -/
theorem subset_of_frontier_convex {U C : Set ℂ} (hU : IsOpen U) (hb : IsBounded U)
    (hC : Convex ℝ C) (h : frontier U ⊆ C) : U ⊆ C := by
  intro z hz
  have key : ∀ d : ℂ, ‖d‖ = 1 → ∃ t > (0 : ℝ), z + t • d ∈ frontier U := by
    intro d hd
    set S := Ici (0 : ℝ) ∩ (fun t : ℝ => z + t • d) ⁻¹' Uᶜ with hS
    have hc : Continuous fun t : ℝ => z + t • d :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hSc : IsClosed S := isClosed_Ici.inter (hU.isClosed_compl.preimage hc)
    obtain ⟨R, hR⟩ := hb.subset_closedBall z
    have hSn : S.Nonempty := by
      refine ⟨|R| + 1, show (0 : ℝ) ≤ |R| + 1 by positivity, fun hm => ?_⟩
      have := hR hm
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one,
        Real.norm_of_nonneg (by positivity)] at this
      linarith [le_abs_self R]
    have hbd : BddBelow S := ⟨0, fun t ht => ht.1⟩
    have hm := hSc.csInf_mem hSn hbd
    have h0 : 0 < sInf S := lt_of_le_of_ne hm.1 fun e => by
      refine hm.2 ?_
      show z + sInf S • d ∈ U
      rw [← e, zero_smul, add_zero]
      exact hz
    refine ⟨sInf S, h0, ?_⟩
    rw [hU.frontier_eq]
    refine ⟨?_, hm.2⟩
    have hcl : sInf S ∈ closure (Ico 0 (sInf S)) := by
      rw [closure_Ico h0.ne]
      exact ⟨h0.le, le_rfl⟩
    refine map_mem_closure (f := fun t : ℝ => z + t • d) hc hcl fun t ht => ?_
    by_contra hn
    exact (csInf_le hbd ⟨ht.1, hn⟩).not_gt ht.2
  obtain ⟨s, hs, hfs⟩ := key 1 norm_one
  obtain ⟨t, ht, hft⟩ := key (-1) (by simp)
  have hst : 0 < s + t := by linarith
  have e : (t / (s + t)) • (z + s • (1 : ℂ)) + (s / (s + t)) • (z + t • (-1 : ℂ)) = z := by
    have : (s : ℂ) + t ≠ 0 := by exact_mod_cast hst.ne'
    simp only [Complex.real_smul]
    push_cast
    field_simp
    ring
  rw [← e]
  exact hC (h hfs) (h hft) (by positivity) (by positivity) (by field_simp; ring)

theorem dia_re (z : ℂ) : (dia z).re = squeeze z.re := rfl

theorem exists_centre {a c : Passage} (htw : TwoWalls a c) {s₀ s₁ t₀ t₁ : ℝ} (hs : s₀ ≤ s₁)
    (h0 : a.pos t₀ = c.pos s₀) (h1 : a.pos t₁ = c.pos s₁) {α β : ℝ}
    (hα : ∀ z ∈ c.pos '' Icc s₀ s₁ ∪ a.pos '' Icc t₀ t₁, z.re ∈ Icc α β) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc s₀ s₁) ∧ InjOn γ (Icc s₀ s₁) ∧
      (∀ s ∈ Icc s₀ s₁, c.pos s ∈ range a.pos → γ s = c.pos s) ∧
      (∀ s ∈ Icc s₀ s₁, c.pos s ∉ range a.pos →
        γ s ∈ upSet a.pos ∩ downSet c.pos ∧ (γ s).re ∈ Ioo α β) := by
  have hla := (strip_lines2 htw a.pos (mem_insert _ _)).1
  have hlc := (strip_lines2 htw c.pos (mem_insert_of_mem _ rfl)).1
  obtain ⟨hac, hai, ha0, ha1⟩ := isArcFrom_phi hla
  obtain ⟨hcc, hci, hc0, hc1⟩ := isArcFrom_phi hlc
  set q₀ := logistic s₀ with hq₀
  set q₁ := logistic s₁ with hq₁
  have hq : q₀ ≤ q₁ := strictMono_logistic.monotone hs
  have hqI : Icc q₀ q₁ ⊆ Ioo 0 1 := fun u hu =>
    ⟨(logistic_mem s₀).1.trans_le hu.1, hu.2.trans_lt (logistic_mem s₁).2⟩
  have hqI' : Icc q₀ q₁ ⊆ Icc 0 1 := hqI.trans Ioo_subset_Icc_self
  set f := phi c.pos with hf
  set K := phi a.pos '' Icc 0 1 with hK
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn hac).isClosed
  set v : ℝ → ℝ := fun u => Function.invFunOn (phi a.pos) (Icc 0 1) (f u) with hv
  have hvK : ∀ u, f u ∈ K → v u ∈ Icc (0 : ℝ) 1 ∧ phi a.pos (v u) = f u := fun u h =>
    ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hexc : ∀ x y, PinExc K f q₀ q₁ x y → Exc a c x y (v x) (v y) := by
    intro x y h
    obtain ⟨hx, hxy, hy, hxK, hyK, hm⟩ := h
    exact ⟨hqI' ⟨hx, hxy.le.trans hy⟩, hqI' ⟨hx.trans hxy.le, hy⟩, (hvK x hxK).1, (hvK y hyK).1,
      hxy, hm, (hvK x hxK).2, (hvK y hyK).2⟩
  set D : ℝ → ℝ → Set ℂ := fun x y => cell a c x y (v x) (v y) with hD
  have hlog : ∀ s, a.pos (logit (logistic s)) = a.pos s := fun s => by rw [logit_logistic]
  have hpinK : ∀ t s, a.pos t = c.pos s → phi a.pos (logistic t) = f (logistic s) := by
    intro t s h
    rw [hf, phi_logistic, phi_logistic, h]
  have h0K : f q₀ ∈ K :=
    ⟨logistic t₀, Ioo_subset_Icc_self (logistic_mem t₀), hpinK t₀ s₀ h0⟩
  have h1K : f q₁ ∈ K :=
    ⟨logistic t₁, Ioo_subset_Icc_self (logistic_mem t₁), hpinK t₁ s₁ h1⟩
  have hloopK : ∀ C : Set ℂ, Convex ℝ C → ∀ x y, PinExc K f q₀ q₁ x y →
      phi a.pos '' Icc (v x) (v y) ⊆ C → f '' Icc x y ⊆ C → D x y ⊆ C := by
    intro C hC x y h hA hB
    obtain ⟨hopen, -, hbd, -, hfr⟩ := cell_props2 (hexc x y h) htw
    refine subset_of_frontier_convex hopen hbd hC ?_
    rw [hfr]
    exact union_subset hA hB
  -- the `a`-parameters of the two end contacts bound the others
  have hvb : ∀ u ∈ Icc q₀ q₁, f u ∈ K → v u ∈ Icc (logistic t₀) (logistic t₁) := by
    intro u hu huK
    have m0 := Ioo_subset_Icc_self (logistic_mem t₀)
    have m1 := Ioo_subset_Icc_self (logistic_mem t₁)
    exact ⟨(order_ac2 htw m0 (hvK u huK).1 (hqI' ⟨le_rfl, hq⟩) (hqI' hu) (hpinK t₀ s₀ h0)
        (hvK u huK).2).2 hu.1,
      (order_ac2 htw (hvK u huK).1 m1 (hqI' hu) (hqI' ⟨hq, le_rfl⟩) (hvK u huK).2
        (hpinK t₁ s₁ h1)).2 hu.2⟩
  have hcpos : ∀ u ∈ Icc q₀ q₁, logit u ∈ Icc s₀ s₁ := by
    intro u hu
    have hu' := logistic_logit (hqI hu)
    refine ⟨strictMono_logistic.le_iff_le.1 ?_, strictMono_logistic.le_iff_le.1 ?_⟩
    · rw [hu']
      exact hu.1
    · rw [hu']
      exact hu.2
  have hapos : ∀ w ∈ Icc (logistic t₀) (logistic t₁), w ∈ Ioo (0 : ℝ) 1 ∧ logit w ∈ Icc t₀ t₁ := by
    intro w hw
    have hw1 : w ∈ Ioo (0 : ℝ) 1 :=
      ⟨(logistic_mem t₀).1.trans_le hw.1, hw.2.trans_lt (logistic_mem t₁).2⟩
    have hw' := logistic_logit hw1
    refine ⟨hw1, strictMono_logistic.le_iff_le.1 ?_, strictMono_logistic.le_iff_le.1 ?_⟩
    · rw [hw']
      exact hw.1
    · rw [hw']
      exact hw.2
  -- the slab of the walls between the two contacts
  set S : Set ℂ := {w | w.re ∈ Icc (squeeze α) (squeeze β)} with hS
  have hSc : Convex ℝ S := (convex_Icc (squeeze α) (squeeze β)).linear_preimage Complex.reLm
  have hsq : Monotone squeeze := fun x y h => by
    unfold squeeze
    have := Real.arctan_strictMono.monotone h
    gcongr
  have hslab : ∀ z : ℂ, z.re ∈ Icc α β → dia z ∈ S := fun z h =>
    ⟨(dia_re z).symm ▸ hsq h.1, (dia_re z).symm ▸ hsq h.2⟩
  have hcS : ∀ u ∈ Icc q₀ q₁, f u ∈ S := by
    intro u hu
    rw [hf, phi_of_mem _ (hqI hu)]
    exact hslab _ (hα _ (Or.inl ⟨_, hcpos u hu, rfl⟩))
  have haS : ∀ w ∈ Icc (logistic t₀) (logistic t₁), phi a.pos w ∈ S := by
    intro w hw
    rw [phi_of_mem _ (hapos w hw).1]
    exact hslab _ (hα _ (Or.inr ⟨_, (hapos w hw).2, rfl⟩))
  have hDS : ∀ x y, PinExc K f q₀ q₁ x y → D x y ⊆ S := by
    intro x y h
    have hx : x ∈ Icc q₀ q₁ := ⟨h.1, h.2.1.le.trans h.2.2.1⟩
    have hy : y ∈ Icc q₀ q₁ := ⟨h.1.trans h.2.1.le, h.2.2.1⟩
    refine hloopK S hSc x y h ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact haS w ⟨(hvb x hx h.2.2.2.1).1.trans hw.1, hw.2.trans (hvb y hy h.2.2.2.2.1).2⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hcS u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩
  have hDd : ∀ x y, PinExc K f q₀ q₁ x y → D x y ⊆ dia '' upSet a.pos ∩ dia '' downSet c.pos :=
    fun x y h => cell_gap2 (hexc x y h) htw
  have hDdia : ∀ x y, PinExc K f q₀ q₁ x y → D x y ⊆ diamond := by
    intro x y h w hw
    obtain ⟨z, -, rfl⟩ := (hDd x y h hw).1
    exact dia_mem z
  have hw : ∀ x y, PinExc K f q₀ q₁ x y → ∃ w : ℝ → ℂ, ContinuousOn w (Icc 0 1) ∧
      InjOn w (Icc 0 1) ∧ w 0 = f x ∧ w 1 = f y ∧ MapsTo w (Ioo 0 1) (D x y) := by
    intro x y h
    have e := hexc x y h
    obtain ⟨hopen, hconn, hbd, hne, hfr⟩ := cell_props2 e htw
    have hball : D x y ⊆ ball 0 1 := by
      intro w hw'
      refine mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans_lt ?_)
      exact hDdia x y h hw'
    obtain ⟨F, hF, -⟩ := (jordan_domain (loop_jordan2 e htw) hopen ⟨hne, hconn⟩ hball hfr).1
    have hmem : ∀ u ∈ Icc x y, f u ∈ K → pt (f u) ∈ frontier (pt '' D x y) := by
      intro u hu _
      rw [N30_1Chart.frontier_pt_image hopen hbd.isCompact_closure, hfr]
      exact ⟨_, Or.inr ⟨u, hu, rfl⟩, rfl⟩
    have hx : x ∈ Icc q₀ q₁ := ⟨h.1, h.2.1.le.trans h.2.2.1⟩
    have hy : y ∈ Icc q₀ q₁ := ⟨h.1.trans h.2.1.le, h.2.2.1⟩
    have hne' : f x ≠ f y := fun e' => h.2.1.ne (hci (hqI' hx) (hqI' hy) e')
    obtain ⟨w, ⟨w1, w2, w3, w4⟩, hm⟩ := N30_1SphereCrosscut.exists_planar_crosscut hF
      (hmem x ⟨le_rfl, h.2.1.le⟩ h.2.2.2.1) (hmem y ⟨h.2.1.le, le_rfl⟩ h.2.2.2.2.1) hne'
    refine ⟨w, w1, w2, w3, w4, fun t ht => ?_⟩
    obtain ⟨z, hz, hzz⟩ := hm ⟨t, ht, rfl⟩
    rwa [OnePoint.coe_injective hzz] at hz
  have hDK : ∀ x y, PinExc K f q₀ q₁ x y → Disjoint (D x y) K := fun x y h =>
    (cell_off_a2 (hexc x y h) htw).symm
  have hDD : ∀ x y x' y', PinExc K f q₀ q₁ x y → PinExc K f q₀ q₁ x' y' → x ≠ x' →
      Disjoint (D x y) (D x' y') := by
    intro x y x' y' h h' hne
    rw [Set.disjoint_left]
    intro w hwm hwm'
    refine hne ?_
    obtain ⟨z, -, rfl⟩ := (hDd x y h hwm).1
    have e1 := cell_isComp2 (hexc x y h) htw hwm
    have e2 := cell_isComp2 (hexc x' y' h') htw hwm'
    have hDD' : D x y = D x' y' := by
      have sub : ∀ x y, PinExc K f q₀ q₁ x y → cell a c x y (v x) (v y) ⊆ range dia :=
        fun x y h => (hDd x y h).trans (inter_subset_left.trans (image_subset_range _ _))
      have := congrArg (image dia) (e1.trans e2.symm)
      rwa [image_preimage_eq_of_subset (sub x y h), image_preimage_eq_of_subset (sub x' y' h')] at this
    have hl : loop a c x y (v x) (v y) = loop a c x' y' (v x') (v y') := by
      rw [← (cell_props2 (hexc x y h) htw).2.2.2.2, ← (cell_props2 (hexc x' y' h') htw).2.2.2.2]
      exact congrArg frontier hDD'
    set m := (x + y) / 2 with hm
    have hmI : m ∈ Ioo x y := ⟨by linarith [h.2.1], by linarith [h.2.1]⟩
    have hmK : f m ∉ K := h.2.2.2.2.2 m hmI
    have hml : f m ∈ loop a c x' y' (v x') (v y') := by
      rw [← hl]
      exact Or.inr ⟨m, Ioo_subset_Icc_self hmI, rfl⟩
    rcases hml with ⟨w, hw', e⟩ | ⟨u, hu, e⟩
    · have e' := hexc x' y' h'
      exact (hmK ⟨w, ⟨e'.v1.1.trans hw'.1, hw'.2.trans e'.v2.2⟩, e⟩).elim
    have hx' : x' ∈ Icc q₀ q₁ := ⟨h'.1, h'.2.1.le.trans h'.2.2.1⟩
    have hy' : y' ∈ Icc q₀ q₁ := ⟨h'.1.trans h'.2.1.le, h'.2.2.1⟩
    have huI : u ∈ Icc q₀ q₁ := ⟨hx'.1.trans hu.1, hu.2.trans hy'.2⟩
    have hmI' : m ∈ Icc q₀ q₁ := ⟨h.1.trans hmI.1.le, hmI.2.le.trans h.2.2.1⟩
    have hum : u = m := hci (hqI' huI) (hqI' hmI') e
    have hux : x' < m := lt_of_le_of_ne (hum ▸ hu.1) fun c' => hmK (c' ▸ h'.2.2.2.1)
    have huy : m < y' := lt_of_le_of_ne (hum ▸ hu.2) fun c' => hmK (c'.symm ▸ h'.2.2.2.2.1)
    exact (pinExc_unique h h' hmI ⟨hux, huy⟩).1
  have hsmall : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x y, PinExc K f q₀ q₁ x y → y - x < δ →
      ∀ z ∈ D x y, dist z (f x) < ε := by
    intro ε hε
    have hfc : Continuous f := continuous_phi hlc
    have hac' : Continuous (phi a.pos) := continuous_phi hla
    obtain ⟨η, hη, H1⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hac'.continuousOn) (ε / 3) (by positivity)
    have H2 : ∃ η' > (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        dist (phi a.pos x) (phi a.pos y) < η' → dist x y < η := by
      set P := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩ {p : ℝ × ℝ | η ≤ dist p.1 p.2} with hP
      have hPc : IsCompact P := (isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
      rcases P.eq_empty_or_nonempty with h | h
      · refine ⟨1, one_pos, fun x hx y hy _ => not_le.1 fun c' => ?_⟩
        have : (x, y) ∈ P := ⟨⟨hx, hy⟩, c'⟩
        rw [h] at this
        exact this
      obtain ⟨p, hp, hmin⟩ := hPc.exists_isMinOn h
        (f := fun p : ℝ × ℝ => dist (phi a.pos p.1) (phi a.pos p.2))
        ((hac'.comp continuous_fst).dist (hac'.comp continuous_snd)).continuousOn
      refine ⟨dist (phi a.pos p.1) (phi a.pos p.2), dist_pos.2 fun e => ?_,
        fun x hx y hy hxy => not_le.1 fun c' => ?_⟩
      · have := hai hp.1.1 hp.1.2 e
        have h2 := hp.2
        rw [mem_setOf_eq, this, dist_self] at h2
        linarith
      · exact (isMinOn_iff.1 hmin (x, y) ⟨⟨hx, hy⟩, c'⟩).not_gt hxy
    obtain ⟨η', hη', H2⟩ := H2
    obtain ⟨δ, hδ, H3⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hfc.continuousOn)
      (min η' (ε / 3)) (lt_min hη' (by positivity))
    refine ⟨δ, hδ, fun x y h hxy z hz => ?_⟩
    have e := hexc x y h
    have hx : x ∈ Icc q₀ q₁ := ⟨h.1, h.2.1.le.trans h.2.2.1⟩
    have hf' : ∀ u ∈ Icc x y, dist (f u) (f x) < min η' (ε / 3) := by
      intro u hu
      refine H3 u ⟨e.u1.1.trans hu.1, hu.2.trans e.u2.2⟩ x e.u1 ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    have hvv : dist (v x) (v y) < η := by
      refine H2 _ e.v1 _ e.v2 ?_
      rw [e.e1, e.e2, dist_comm]
      exact (hf' y ⟨h.2.1.le, le_rfl⟩).trans_le (min_le_left _ _)
    have hC : D x y ⊆ closedBall (f x) (ε / 3) := by
      refine hloopK _ (convex_closedBall _ _) x y h ?_ ?_
      · rintro _ ⟨w, hw', rfl⟩
        rw [mem_closedBall]
        simp only [hf]
        rw [← e.e1]
        refine (H1 w ⟨e.v1.1.trans hw'.1, hw'.2.trans e.v2.2⟩ _ e.v1 ?_).le
        have h1 := (abs_lt.1 (show |v x - v y| < η from hvv)).1
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hw'.1, hw'.2]
      · rintro _ ⟨u, hu, rfl⟩
        exact ((hf' u hu).trans_le (min_le_right _ _)).le
    exact (mem_closedBall.1 (hC hz)).trans_lt (by linarith)
  obtain ⟨σ, σc, σi, σpin, σoff⟩ := exists_glue (s₀ := q₀) (s₁ := q₁) hKc
    (continuous_phi hlc).continuousOn (hci.mono hqI') h0K h1K D hw hDK hDD hsmall
  have hlI : ∀ s ∈ Icc s₀ s₁, logistic s ∈ Icc q₀ q₁ := fun s h =>
    ⟨strictMono_logistic.monotone h.1, strictMono_logistic.monotone h.2⟩
  have hKr : ∀ s, f (logistic s) ∈ K ↔ c.pos s ∈ range a.pos := by
    intro s
    rw [hf, phi_logistic]
    constructor
    · rintro ⟨w, hw', e⟩
      rcases hw'.1.eq_or_lt with h | h
      · rw [← h, ha0] at e
        exact (neg_one_notMem_diamond (e ▸ dia_mem _)).elim
      rcases hw'.2.eq_or_lt with h' | h'
      · rw [h', ha1] at e
        exact (one_notMem_diamond (e ▸ dia_mem _)).elim
      rw [phi_of_mem _ ⟨h, h'⟩] at e
      exact ⟨_, dia_injective e⟩
    · rintro ⟨t, e⟩
      exact ⟨logistic t, Ioo_subset_Icc_self (logistic_mem t), by rw [phi_logistic, e]⟩
  have hσd : ∀ u ∈ Icc q₀ q₁, σ u ∈ diamond := by
    intro u hu
    by_cases huK : f u ∈ K
    · rw [σpin u hu huK, phi_of_mem _ (hqI hu)]
      exact dia_mem _
    · obtain ⟨x, y, h, -, hm⟩ := σoff u hu huK
      exact hDdia x y h hm
  refine ⟨fun s => diaInv (σ (logistic s)), ?_, ?_, ?_, ?_⟩
  · exact continuousOn_diaInv.comp (σc.comp continuous_logistic.continuousOn hlI)
      fun s hs' => hσd _ (hlI s hs')
  · intro s hs' s' hs'' e
    have e' := congrArg dia e
    simp only at e'
    rw [dia_diaInv (hσd _ (hlI s hs')), dia_diaInv (hσd _ (hlI s' hs''))] at e'
    exact strictMono_logistic.injective (σi (hlI s hs') (hlI s' hs'') e')
  · intro s hs' h
    simp only
    rw [σpin _ (hlI s hs') ((hKr s).2 h), phi_logistic, diaInv_dia]
  · intro s hs' h
    obtain ⟨x, y, he, -, hm⟩ := σoff _ (hlI s hs') (fun c' => h ((hKr s).1 c'))
    obtain ⟨⟨z, hz, ez⟩, ⟨z', hz', ez'⟩⟩ := hDd x y he hm
    have hzz : z' = z := dia_injective (ez'.trans ez.symm)
    have hg : diaInv (σ (logistic s)) = z := by rw [← ez, diaInv_dia]
    refine ⟨?_, ?_⟩
    · simp only [hg]
      exact ⟨hz, hzz ▸ hz'⟩
    · -- the cell is open and in the slab, hence strictly inside it
      have hopen := (cell_props2 (hexc x y he) htw).1
      have hint : σ (logistic s) ∈ interior S := interior_maximal (hDS x y he) hopen hm
      have hS' : interior S ⊆ {w : ℂ | w.re ∈ Ioo (squeeze α) (squeeze β)} := by
        have := Complex.interior_preimage_re (Icc (squeeze α) (squeeze β))
        rw [interior_Icc] at this
        exact this.subset
      have h2 := hS' hint
      rw [mem_setOf_eq, ← ez, dia_re] at h2
      simp only [hg]
      exact ⟨not_le.1 fun c' => h2.1.not_ge (hsq c'), not_le.1 fun c' => h2.2.not_ge (hsq c')⟩

end IGBlueprint.Lib.N77_4
