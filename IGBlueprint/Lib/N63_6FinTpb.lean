import IGBlueprint.Lib.N63_6FinTpa
import IGBlueprint.Lib.N62_4SymmetricDisk

/-!
# Node 63.6: the symmetric domain of a slit in a window

`Qd f G r`: the points of the plane which, folded to the closed upper half-plane, are mapped by the chart `f` of the slit into the image
of the disk of radius `r`. It is a symmetric, bounded, simply connected domain (`qd_sc`), so it has a symmetric Riemann map (`exists_phi`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc)

/-- The fold to the closed upper half-plane. -/
def fold (v : ℂ) : ℂ := ⟨v.re, |v.im|⟩

theorem fold_cont : Continuous fold := by
  have : fold = fun v => (v.re : ℂ) + ((|v.im| : ℝ) : ℂ) * I := funext fun v => (mk_eq_add_mul_I _ _)
  rw [this]; fun_prop

theorem fold_mem (v : ℂ) : fold v ∈ Hc := abs_nonneg v.im

theorem fold_eq {v : ℂ} (h : v ∈ Hc) : fold v = v := Complex.ext rfl (abs_of_nonneg h)

theorem fold_conj (v : ℂ) : fold (conj v) = fold v := Complex.ext rfl (by simp [fold])

theorem fold_low {v : ℂ} (h : v ∉ Hc) : conj v ∈ Hc ∧ fold v = conj v := by
  have h1 : v.im < 0 := not_le.1 h
  have h2 : conj v ∈ Hc := by show 0 ≤ (conj v).im; rw [conj_im]; linarith
  exact ⟨h2, by rw [← fold_conj, fold_eq h2]⟩

theorem fold_norm (v : ℂ) : ‖fold v‖ = ‖v‖ := by
  by_cases h : v ∈ Hc
  · rw [fold_eq h]
  · rw [(fold_low h).2, norm_conj]

/-- The domain. -/
def Qd (f G : ℂ → ℂ) (r : ℝ) : Set ℂ := {v | f (fold v) ∈ G '' ball 0 r}

theorem mem_qd {f G : ℂ → ℂ} {r : ℝ} {v : ℂ} : v ∈ Qd f G r ↔ f (fold v) ∈ G '' ball 0 r := Iff.rfl

theorem arc_conn (r : ℝ) (h : 0 ≤ r) : IsPreconnected {u : ℂ | 0 ≤ u.im ∧ ‖u‖ = r} := by
  have h1 : {u : ℂ | 0 ≤ u.im ∧ ‖u‖ = r} = (fun t : ℝ => (r:ℂ) * Complex.exp (t * I)) '' Icc 0 Real.pi := by
    ext u
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨u.arg, ⟨Complex.arg_nonneg_iff.2 h1, Complex.arg_le_pi u⟩, ?_⟩
      show (r:ℂ) * _ = u
      rw [← h2, Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · show 0 ≤ ((r:ℂ) * Complex.exp (t * I)).im
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]; exact mul_nonneg h (Real.sin_nonneg_of_mem_Icc ht)
      · show ‖(r:ℂ) * Complex.exp (t * I)‖ = r
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h]
  rw [h1]
  exact isPreconnected_Icc.image _ (by fun_prop)

section Dom

variable {G f : ℂ → ℂ} {U T : Set ℂ} {x w ρ r : ℝ}

theorem f_fold_cont (S : Slc f U T x w) : Continuous fun v => f (fold v) :=
  S.cont.comp_continuous fold_cont fold_mem

theorem qd_open (W : Gc G) (S : Slc f U T x w) (hr : r ≤ 2) : IsOpen (Qd f G r) :=
  (W.op isOpen_ball (ball_subset_ball hr)).preimage (f_fold_cont S)

theorem qd_conj {v : ℂ} : conj v ∈ Qd f G r ↔ v ∈ Qd f G r := by
  unfold Qd; rw [mem_ofPred_eq, mem_ofPred_eq, fold_conj]

/-- Preimages of bounded sets are bounded. -/
theorem f_proper (S : Slc f U T x w) {B : Set ℂ} (hB : Bornology.IsBounded B) : Bornology.IsBounded {v | v ∈ Hc ∧ f v ∈ B} := by
  obtain ⟨M, hM⟩ := S.bdd
  obtain ⟨N, hN⟩ := hB.exists_norm_le
  refine (isBounded_iff_forall_norm_le).2 ⟨M + N, fun v hv => ?_⟩
  calc ‖v‖ = ‖f v - (f v - v)‖ := by congr 1; ring
    _ ≤ ‖f v‖ + ‖f v - v‖ := norm_sub_le _ _
    _ ≤ M + N := by linarith [hM v hv.1, hN _ hv.2]

/-- Images of closed sets are closed. -/
theorem f_closed (S : Slc f U T x w) {F : Set ℂ} (hF : IsClosed F) (hs : F ⊆ Hc) : IsClosed (f '' F) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hy
  choose v hv hve using hu
  have h1 : Bornology.IsBounded (range v) := by
    refine (f_proper S (Metric.isBounded_range_of_tendsto _ hy)).subset ?_
    rintro _ ⟨n, rfl⟩; exact ⟨hs (hv n), n, (hve n).symm⟩
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_bounded h1 fun n => mem_range_self n
  have haF : a ∈ F := hF.mem_of_tendsto ha (Eventually.of_forall fun n => hv _)
  refine ⟨a, haF, tendsto_nhds_unique ?_ (hy.comp hφ.tendsto_atTop)⟩
  have h2 : Tendsto (v ∘ φ) atTop (𝓝[Hc] a) := tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall fun n => hs (hv _)⟩
  have h3 := (S.cont a (hs haF)).tendsto.comp h2
  exact h3.congr fun n => hve _

variable (W : Gc G) (S : Slc f U T x w) (h0 : 0 < ρ) (h1 : ρ < r) (h2 : r < 2) (hT : T ⊆ G '' hd ρ)
include W S h0 h1 h2 hT

omit W S h2 h0 in
theorem T_sub : T ⊆ G '' ball 0 r := hT.trans (image_mono fun _ hu => mem_ball_zero_iff.2 (hu.2.trans_lt h1))

theorem qd_zero : (0:ℂ) ∈ Qd f G r := by
  rw [mem_qd]
  rw [fold_eq (show (0:ℂ) ∈ Hc by simp [Hc])]
  have := (S.tip 0).2 (Or.inl rfl)
  rw [ofReal_zero] at this
  rw [this]
  exact T_sub h1 hT S.tx

omit h0 h1 hT in
theorem qd_bdd : Bornology.IsBounded (Qd f G r) := by
  have h3 : Bornology.IsBounded (G '' ball 0 r) := (W.cpt (isCompact_closedBall 0 r) (closedBall_subset_ball h2)).isBounded.subset
    (image_mono ball_subset_closedBall)
  obtain ⟨M, hM⟩ := (f_proper S h3).exists_norm_le
  refine (isBounded_iff_forall_norm_le).2 ⟨M, fun v hv => ?_⟩
  rw [← fold_norm]; exact hM _ ⟨fold_mem v, hv⟩

/-- The upper half of the domain. -/
theorem qd_upper {v : ℂ} (hv : v ∈ H) : v ∈ Qd f G r ↔ f v ∈ U ∩ G '' halfDisk r := by
  rw [mem_qd]
  rw [fold_eq (N59_2Fin.H_sub hv)]
  constructor
  · rintro ⟨u, hu, e⟩
    have h3 := S.bij.mapsTo hv
    refine ⟨h3, u, ⟨(W.im_pos (ball_subset_ball h2.le hu)).1 (by rw [e]; exact (S.sub h3).1), hu⟩, e⟩
  · rintro ⟨-, u, hu, e⟩; exact ⟨u, hu.2, e⟩

theorem qd_conn : IsPreconnected (Qd f G r) := by
  have hupper : IsPreconnected (Qd f G r ∩ H) := by
    set e := QuantumZipper.CA.univalentOPH QuantumZipper.isOpen_H S.hol S.bij.injOn
    have h3 : Qd f G r ∩ H = e.symm '' (U ∩ G '' halfDisk r) := by
      ext v
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨f v, (qd_upper W S h0 h1 h2 hT h4).1 h3, QuantumZipper.CA.univalentOPH_symm_apply_apply QuantumZipper.isOpen_H S.hol S.bij.injOn h4⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨v, hv, rfl⟩ := S.bij.surjOn hy.1
        have h4 : e.symm (f v) = v := QuantumZipper.CA.univalentOPH_symm_apply_apply QuantumZipper.isOpen_H S.hol S.bij.injOn hv
        rw [h4]; exact ⟨(qd_upper W S h0 h1 h2 hT hv).2 hy, hv⟩
    rw [h3]
    refine (part_conn W S h0 (h1.trans h2) hT h1 h2.le).image _ ?_
    have h4 := (QuantumZipper.CA.differentiableOn_univalentOPH_symm QuantumZipper.isOpen_H S.hol S.bij.injOn).continuousOn
    refine h4.mono fun y hy => ?_
    obtain ⟨v, hv, e⟩ := S.bij.surjOn hy.1; exact ⟨v, hv, e⟩
  have hbar : IsPreconnected (Qd f G r ∩ Hc) := by
    refine hupper.subset_closure (inter_subset_inter_right _ N59_2Fin.H_sub) ?_
    rintro v ⟨h3, h4⟩
    have h5 : v ∈ closure H := by
      have h6 : closure (QuantumZipper.H) = QuantumZipper.Hbar := cl_H
      exact h6.symm ▸ h4
    rw [inter_comm]
    have h6 := (qd_open W S h2.le).closure_inter (s := H)
    exact mem_closure_iff.2 fun o ho hvo => by
      obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := mem_closure_iff.1 h5 _ (ho.inter (qd_open W S h2.le)) ⟨hvo, h3⟩
      exact ⟨y, hy1, hy3, hy2⟩
  have hlow : IsPreconnected (conj '' (Qd f G r ∩ Hc)) := hbar.image _ continuous_conj.continuousOn
  have hz := qd_zero W S h0 h1 h2 hT
  have hzc : (0:ℂ) ∈ Hc := by simp [Hc]
  have h3 : Qd f G r = (Qd f G r ∩ Hc) ∪ conj '' (Qd f G r ∩ Hc) := by
    ext v
    constructor
    · intro hv
      by_cases h : v ∈ Hc
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨conj v, ⟨qd_conj.2 hv, (fold_low h).1⟩, conj_conj v⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact h.1
      · exact qd_conj.2 hy.1
  rw [h3]
  exact hbar.union 0 ⟨hz, hzc⟩ ⟨0, ⟨hz, hzc⟩, map_zero _⟩ hlow

/-- **There is no island.** -/
theorem qd_island {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ (Qd f G r)ᶜ) (hc : IsClosed ((Qd f G r)ᶜ \ K)) :
    ¬ (K ∩ Hc).Nonempty := by
  rintro ⟨a, ha⟩
  have hHc : IsClosed Hc := isClosed_le continuous_const continuous_im
  set M := f '' (K ∩ Hc)
  set R := f '' (((Qd f G r)ᶜ \ K) ∩ Hc)
  have hMc : IsCompact M := (hK.inter_right hHc).image_of_continuousOn (S.cont.mono inter_subset_right)
  have hRc : IsClosed R := f_closed S (hc.inter hHc) inter_subset_right
  have hoffM : ∀ y ∈ M, y ∈ Hc ∧ y ∉ G '' ball 0 r := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨S.im v hv.2, fun h => hKs hv.1 (by rw [mem_qd]; rwa [fold_eq hv.2])⟩
  have hoffR : ∀ y ∈ R, y ∈ Hc ∧ y ∉ G '' ball 0 r := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨S.im v hv.2, fun h => hv.1.1 (by rw [mem_qd]; rwa [fold_eq hv.2])⟩
  have hcov : ∀ y ∈ Hc, y ∉ G '' ball 0 r → y ∈ M ∨ y ∈ R := fun y hy hn => by
    obtain ⟨v, hv, rfl⟩ := outside W S h0 (h1.trans h2) hT hy fun h => hn (image_mono (fun _ hu => mem_ball_zero_iff.2 (hu.2.trans_lt h1)) h)
    have hvQ : v ∈ (Qd f G r)ᶜ := fun h => hn (by rw [mem_qd] at h; rwa [fold_eq hv] at h)
    by_cases h : v ∈ K
    · exact Or.inl ⟨v, ⟨h, hv⟩, rfl⟩
    · exact Or.inr ⟨v, ⟨⟨hvQ, h⟩, hv⟩, rfl⟩
  have hdis : ∀ y ∈ M, y ∉ R := by
    rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', e⟩
    have h3 := (hoffM _ ⟨v, hv, rfl⟩).2
    have := S.uniq hv.2 hv'.2 (fun h => h3 (T_sub h1 hT h)) e.symm
    rw [this] at hv; exact hv'.1.2 hv.1
  have hMn : M.Nonempty := ⟨_, a, ha, rfl⟩
  -- the image of the arc
  have hr0 : 0 < r := h0.trans h1
  have harcb : {u : ℂ | 0 ≤ u.im ∧ ‖u‖ = r} ⊆ ball (0:ℂ) 2 := fun u hu => mem_ball_zero_iff.2 (by rw [hu.2]; exact h2)
  set Γ := G '' {u : ℂ | 0 ≤ u.im ∧ ‖u‖ = r}
  have hΓc : IsPreconnected Γ := (arc_conn r hr0.le).image _ (W.hol.continuousOn.mono harcb)
  have hΓo : ∀ y ∈ Γ, y ∈ Hc ∧ y ∉ G '' ball 0 r := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(W.im_nn (harcb hu)).2 hu.1, ?_⟩
    rintro ⟨u', hu', e⟩
    rw [W.inj (ball_subset_ball h2.le hu') (harcb hu) e] at hu'
    rw [mem_ball_zero_iff, hu.2] at hu'; exact lt_irrefl _ hu'
  set P := G '' hd r
  have hPc : IsCompact P := W.cpt (hd_compact r) (hd_two h2)
  have hPn : (Hc ∩ P).Nonempty := ⟨G 0, (W.im_nn (mem_ball_self two_pos)).2 le_rfl, 0, ⟨le_rfl, by rw [norm_zero]; exact hr0.le⟩, rfl⟩
  have hPcov : ∀ y ∈ Hc, y ∈ G '' ball 0 r → y ∈ P := by
    rintro _ hy ⟨u, hu, rfl⟩
    exact ⟨u, ⟨(W.im_nn (ball_subset_ball h2.le hu)).1 hy, (mem_ball_zero_iff.1 hu).le⟩, rfl⟩
  have hPedge : ∀ y ∈ P, y ∉ G '' ball 0 r → y ∈ Γ := by
    rintro _ ⟨u, hu, rfl⟩ hn
    exact ⟨u, ⟨hu.1, le_antisymm hu.2 (not_lt.1 fun h => hn ⟨u, mem_ball_zero_iff.2 h, rfl⟩)⟩, rfl⟩
  have hside := isPreconnected_closed_iff.1 hΓc M R hMc.isClosed hRc fun y hy => hcov y (hΓo y hy).1 (hΓo y hy).2
  by_cases hΓM : (Γ ∩ M).Nonempty
  · -- everything lies in a bounded set
    have hΓR : ∀ y ∈ Γ, y ∉ R := fun y hy h => by
      obtain ⟨p, -, hp1, hp2⟩ := hside hΓM ⟨y, hy, h⟩
      exact hdis p hp1 hp2
    have h3 : Hc ⊆ M ∪ P := fun y hy => by
      by_contra hn
      have h4 : y ∉ G '' ball 0 r := fun h => hn (Or.inr (hPcov y hy h))
      have h5 : y ∈ R := (hcov y hy h4).resolve_left fun h => hn (Or.inl h)
      obtain ⟨p, -, hp1, hp2⟩ := isPreconnected_closed_iff.1 Hc_conn (M ∪ P) R (hMc.isClosed.union hPc.isClosed) hRc
        (fun c hc => by
          by_cases h6 : c ∈ G '' ball 0 r
          · exact Or.inl (Or.inr (hPcov c hc h6))
          · rcases hcov c hc h6 with h7 | h7
            · exact Or.inl (Or.inl h7)
            · exact Or.inr h7) (by obtain ⟨p, hp⟩ := hPn; exact ⟨p, hp.1, Or.inr hp.2⟩) ⟨y, hy, h5⟩
      rcases hp1 with h6 | h6
      · exact hdis p h6 hp2
      · exact hΓR p (hPedge p h6 (hoffR p hp2).2) hp2
    obtain ⟨N, hN⟩ := ((hMc.union hPc).isBounded.subset h3).exists_norm_le
    have h4 := hN (((|N| + 1 : ℝ) : ℂ)) (by simp [Hc])
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
    linarith [le_abs_self N]
  · obtain ⟨p, -, hp1, hp2⟩ := isPreconnected_closed_iff.1 Hc_conn M (R ∪ P) hMc.isClosed (hRc.union hPc.isClosed)
      (fun c hc => by
        by_cases h6 : c ∈ G '' ball 0 r
        · exact Or.inr (Or.inr (hPcov c hc h6))
        · rcases hcov c hc h6 with h7 | h7
          · exact Or.inl h7
          · exact Or.inr (Or.inl h7)) (by obtain ⟨y, hy⟩ := hMn; exact ⟨y, (hoffM y hy).1, hy⟩)
      (by obtain ⟨p, hp⟩ := hPn; exact ⟨p, hp.1, Or.inr hp.2⟩)
    rcases hp2 with h6 | h6
    · exact hdis p hp1 h6
    · exact hΓM ⟨p, hPedge p h6 (hoffM p hp1).2, hp1⟩

/-- **The domain is simply connected.** -/
theorem qd_sc : IsSimplyConnected (Qd f G r) := by
  have ho := qd_open W S h2.le
  refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded ho ⟨⟨0, qd_zero W S h0 h1 h2 hT⟩, qd_conn W S h0 h1 h2 hT⟩ fun a ha hb => ?_
  obtain ⟨K, k1, k2, k3, k4⟩ := InteractingSLE.exists_isCompact_isClosed_diff_of_isBounded_connectedComponentIn ho.isClosed_compl ha hb
  by_cases h : a ∈ Hc
  · exact qd_island W S h0 h1 h2 hT k2 k1 k4 ⟨a, k3, h⟩
  · have himg : ∀ A : Set ℂ, conj '' A = conj ⁻¹' A := fun A => congrFun (image_eq_preimage_of_inverse conj_conj conj_conj) A
    refine qd_island W S h0 h1 h2 hT (K := conj '' K) (k2.image continuous_conj) ?_ ?_ ⟨conj a, ⟨a, k3, rfl⟩, (fold_low h).1⟩
    · rintro _ ⟨v, hv, rfl⟩ h3; exact k1 hv (qd_conj.1 h3)
    · have h3 : (Qd f G r)ᶜ \ (conj '' K) = conj ⁻¹' ((Qd f G r)ᶜ \ K) := by
        rw [himg]; ext v
        simp only [Set.mem_sdiff, mem_compl_iff, mem_preimage, qd_conj]
      rw [h3]; exact k4.preimage continuous_conj

/-- **The symmetric Riemann map of the domain.** -/
theorem exists_phi : ∃ φ : ℂ → ℂ, BijOn φ (ball 0 1) (Qd f G r) ∧ N5_2Fin.Sym 1 φ := by
  have hb := qd_bdd W S h2
  obtain ⟨L, l1, l2, l3, l4, l5⟩ := N62_4.symmetric_disk (qd_open W S h2.le) (qd_conn W S h0 h1 h2 hT) (qd_sc W S h0 h1 h2 hT)
    (fun h => by
      rw [h] at hb
      exact NormedSpace.unbounded_univ ℝ ℂ hb) (qd_zero W S h0 h1 h2 hT) fun v hv => qd_conj.2 hv
  refine ⟨L, l1, one_pos, l2, l1.injOn, fun y hy => ?_, fun z hz h => N62_4.symmetric_disk_upper l2 l1.injOn l4 l5 ⟨hz, h⟩, l3⟩
  have h3 := l5 y (by rw [mem_ball_zero_iff, Complex.norm_real]; exact hy)
  rw [conj_ofReal] at h3
  exact conj_eq_iff_im.1 h3.symm

end Dom

end IGBlueprint.Lib.N63_6Fin
