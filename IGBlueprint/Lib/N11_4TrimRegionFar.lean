import IGBlueprint.Lib.N11_4TrimFarStmt
import IGBlueprint.Lib.N11_4TrimRegion
import IGBlueprint.Lib.N36_3Disk
import IGBlueprint.Lib.N15_3Access
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-! # Node 11.4: the far end of the region of the trimmed alternative chord

The far end of the alternative chord is seen from the base point of the gates, off the transverse
arcs (`TrimAltFarStep`).  Two applications of Janiszewski's lemma in the half plane: the far end is
reached off the flanks and the arcs through the region of the path's chord, and off the completion
through the levels of the first end. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

namespace FarPf

/-! ### Janiszewski in the half plane -/

theorem cayley_circle {w : ℂ} (hw : ‖w‖ = 1) : N7_4.cayley w ∉ half := by
  by_cases h1 : w = 1
  · rw [N7_4.cayley, if_pos h1]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  · rw [N7_4.cayley, if_neg h1]
    rintro ⟨z, hz, e⟩
    have e' : z = N7_4.cayleyℂ w := OnePoint.coe_injective e
    have him : (N7_4.cayleyℂ w).im = 0 := by
      rw [N7_4.cayleyℂ_im h1, Complex.normSq_eq_norm_sq, hw, one_pow, sub_self, zero_div]
    have h0 : (0 : ℝ) < z.im := hz
    rw [e', him] at h0
    exact lt_irrefl _ h0

theorem toDisk_ball {x : Sph} (hx : x ∈ half) : ‖N36_3.toDisk x‖ < 1 := by
  have h := N36_3.toDisk_mem (subset_closure hx)
  rw [mem_closedBall, dist_zero_right] at h
  rcases h.lt_or_eq with h | h
  · exact h
  · have e := N36_3.cayley_toDisk (subset_closure hx)
    exact absurd (show N7_4.cayley (N36_3.toDisk x) ∈ half by rw [e]; exact hx) (cayley_circle h)

theorem toDisk_circle {x : Sph} (hx : x ∈ closure half) (h : x ∉ half) : ‖N36_3.toDisk x‖ = 1 := by
  have h1 := N36_3.toDisk_mem hx
  rw [mem_closedBall, dist_zero_right] at h1
  rcases h1.lt_or_eq with h1 | h1
  · exact absurd (N36_3.cayley_toDisk hx ▸ N7_4.cayley_mapsTo_half h1) h
  · exact h1

/-- The boundary of the half plane. -/
theorem isPreconnected_bd : IsPreconnected (closure half \ half) := by
  have e : closure half \ half = N7_4.cayley '' sphere (0 : ℂ) 1 := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxh⟩
      exact ⟨N36_3.toDisk x, mem_sphere_zero_iff_norm.2 (toDisk_circle hx hxh), N36_3.cayley_toDisk hx⟩
    · rintro x ⟨w, hw, rfl⟩
      exact ⟨N7_4.cayley_mapsTo_closure (sphere_subset_closedBall hw),
        cayley_circle (mem_sphere_zero_iff_norm.1 hw)⟩
  rw [e]
  have h : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact_mod_cast one_lt_two
  exact (isPreconnected_sphere h 0 1).image _ (N7_4.continuousOn_cayley.mono sphere_subset_closedBall)

theorem preconnected_cut {S : Set Sph} (hS : IsClosed S) (h : IsPreconnected S) (hc : halfᶜ ⊆ S) :
    IsPreconnected (S ∩ closure half) := by
  refine isPreconnected_closed_iff.2 fun U V hU hV hsub hSU hSV => ?_
  set T := S ∩ closure half with hT
  have hTc : IsClosed T := hS.inter isClosed_closure
  set U' := T ∩ U with hU'
  set V' := T ∩ V with hV'
  have hU'c : IsClosed U' := hTc.inter hU
  have hV'c : IsClosed V' := hTc.inter hV
  by_contra hne
  have dis : ∀ x, x ∈ U' → x ∈ V' → False := fun x a b => hne ⟨x, a.1, a.2, b.2⟩
  have hbdT : closure half \ half ⊆ T := fun x hx => ⟨hc hx.2, hx.1⟩
  have key : ∀ (A B : Set Sph), IsClosed A → IsClosed B → A ⊆ T → B ⊆ T → T ⊆ A ∪ B →
      (∀ x, x ∈ A → x ∈ B → False) → A.Nonempty → B.Nonempty → closure half \ half ⊆ A → False := by
    intro A B hA hB hAT hBT hcov hd hAne hBne hbd
    have hcl : closure halfᶜ ∩ closure half ⊆ closure half \ half := by
      rw [N15_3Acc.isClosed_compl_half.closure_eq]
      exact fun x hx => ⟨hx.2, hx.1⟩
    have := isPreconnected_closed_iff.1 h (A ∪ halfᶜ) B (hA.union N15_3Acc.isClosed_compl_half) hB
      (fun x hx => by
        by_cases hxh : x ∈ closure half
        · rcases hcov ⟨hx, hxh⟩ with a | b
          · exact Or.inl (Or.inl a)
          · exact Or.inr b
        · exact Or.inl (Or.inr fun hh => hxh (subset_closure hh)))
      (hAne.mono fun x hx => ⟨(hAT hx).1, Or.inl hx⟩)
      (hBne.mono fun x hx => ⟨(hBT hx).1, hx⟩)
    obtain ⟨x, -, hx | hx, hxB⟩ := this
    · exact hd x hx hxB
    · exact hd x (hbd ⟨(hBT hxB).2, hx⟩) hxB
  have cov : T ⊆ U' ∪ V' := fun x hx => (hsub hx).imp (fun a => ⟨hx, a⟩) fun b => ⟨hx, b⟩
  have hbd : closure half \ half ⊆ U' ∨ closure half \ half ⊆ V' := by
    by_contra hh
    rw [not_or, not_subset, not_subset] at hh
    obtain ⟨⟨a, ha, haU⟩, b, hb, hbV⟩ := hh
    have := isPreconnected_closed_iff.1 isPreconnected_bd U' V' hU'c hV'c (hbdT.trans cov)
      ⟨b, hb, (cov (hbdT hb)).resolve_right hbV⟩ ⟨a, ha, (cov (hbdT ha)).resolve_left haU⟩
    obtain ⟨x, -, a, b⟩ := this
    exact dis x a b
  rcases hbd with hbd | hbd
  · exact key U' V' hU'c hV'c inter_subset_left inter_subset_left cov dis hSU hSV hbd
  · exact key V' U' hV'c hU'c inter_subset_left inter_subset_left (by rwa [union_comm])
      (fun x a b => dis x b a) hSV hSU hbd

/-- Two closed sets which contain the complement of the half plane and whose intersection is connected do not separate together
two points which neither of them separates. -/
theorem half_janiszewski {F₁ F₂ : Set Sph} (h₁ : IsClosed F₁) (h₂ : IsClosed F₂) (hc₁ : halfᶜ ⊆ F₁) (hc₂ : halfᶜ ⊆ F₂)
    (hI : IsPreconnected (F₁ ∩ F₂)) {s o : Sph} (a₁ : o ∈ connectedComponentIn (half \ F₁) s)
    (a₂ : o ∈ connectedComponentIn (half \ F₂) s) : o ∈ connectedComponentIn (half \ (F₁ ∪ F₂)) s := by
  have hs₁ : s ∈ half \ F₁ := connectedComponentIn_nonempty_iff.1 ⟨o, a₁⟩
  have hs₂ : s ∈ half \ F₂ := connectedComponentIn_nonempty_iff.1 ⟨o, a₂⟩
  have ho₁ : o ∈ half \ F₁ := connectedComponentIn_subset _ _ a₁
  have ho₂ : o ∈ half \ F₂ := connectedComponentIn_subset _ _ a₂
  set Ann : Set ℂ := Complex.exp '' (Complex.re ⁻¹' Icc 0 (Real.log 2)) with hAnn
  have hAc : IsPreconnected Ann :=
    ((convex_Icc _ _).linear_preimage Complex.reLm).isPreconnected.image _ Complex.continuous_exp.continuousOn
  have annmem : ∀ w : ℂ, w ∈ Ann ↔ 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 := by
    intro w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Complex.norm_exp]
      refine ⟨Real.one_le_exp hz.1, ?_⟩
      exact (Real.exp_le_exp.2 hz.2).trans (Real.exp_log two_pos).le
    · rintro ⟨a, b⟩
      have hw : w ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos a)
      refine ⟨Complex.log w, ?_, Complex.exp_log hw⟩
      show (Complex.log w).re ∈ Icc 0 (Real.log 2)
      rw [Complex.log_re]
      exact ⟨Real.log_nonneg a, Real.log_le_log (lt_of_lt_of_le one_pos a) b⟩
  have Acpt : IsCompact Ann := by
    have e : Ann = closedBall 0 2 ∩ (fun w => ‖w‖) ⁻¹' Ici 1 := by
      ext w
      rw [annmem, mem_inter_iff, mem_closedBall, dist_zero_right]
      exact and_comm
    rw [e]
    exact (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage continuous_norm)
  set B : Set Sph → Set ℂ := fun F => closedBall (0 : ℂ) 1 ∩ N7_4.cayley ⁻¹' F with hB
  have Bc : ∀ F : Set Sph, IsClosed F → IsCompact (B F) := fun F hF =>
    (isCompact_closedBall _ _).of_isClosed_subset
      (N7_4.continuousOn_cayley.preimage_isClosed_of_isClosed isClosed_closedBall hF) inter_subset_left
  have hIpre : IsPreconnected (B (F₁ ∩ F₂)) := by
    have e : B (F₁ ∩ F₂) = N36_3.toDisk '' (F₁ ∩ F₂ ∩ closure half) := by
      apply Subset.antisymm
      · rintro w ⟨hw, hf⟩
        exact ⟨N7_4.cayley w, ⟨hf, N7_4.cayley_mapsTo_closure hw⟩, N36_3.toDisk_cayley w⟩
      · rintro w ⟨x, ⟨hx, hxc⟩, rfl⟩
        exact ⟨N36_3.toDisk_mem hxc, show N7_4.cayley _ ∈ F₁ ∩ F₂ by rw [N36_3.cayley_toDisk hxc]; exact hx⟩
    rw [e]
    exact (preconnected_cut (h₁.inter h₂) hI (subset_inter hc₁ hc₂)).image _
      (N36_3.continuousOn_toDisk.mono inter_subset_right)
  have h1A : (1 : ℂ) ∈ Ann := (annmem 1).2 (by norm_num)
  have h1B : (1 : ℂ) ∈ B (F₁ ∩ F₂) := by
    refine ⟨by simp, ?_⟩
    have e : N7_4.cayley 1 = pole := if_pos rfl
    have hp : pole ∈ halfᶜ := fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
    show N7_4.cayley 1 ∈ F₁ ∩ F₂
    rw [e]
    exact ⟨hc₁ hp, hc₂ hp⟩
  have hinter : (Ann ∪ B F₁) ∩ (Ann ∪ B F₂) = Ann ∪ B (F₁ ∩ F₂) := by
    rw [← union_inter_distrib_left]
    congr 1
    ext w
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩
  have out : ∀ (F : Set Sph) (x : Sph), x ∈ half → x ∉ F → N36_3.toDisk x ∉ Ann ∪ B F := by
    rintro F x hx hxF (h | h)
    · exact (toDisk_ball hx).not_ge ((annmem _).1 h).1
    · exact hxF (N36_3.cayley_toDisk (subset_closure hx) ▸ h.2)
  have comp : ∀ F : Set Sph, o ∈ connectedComponentIn (half \ F) s → s ∈ half \ F →
      N36_3.toDisk o ∈ connectedComponentIn (Ann ∪ B F)ᶜ (N36_3.toDisk s) := by
    intro F a hs
    have hp : IsPreconnected (N36_3.toDisk '' connectedComponentIn (half \ F) s) :=
      isPreconnected_connectedComponentIn.image _ (N36_3.continuousOn_toDisk.mono
        ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans subset_closure)))
    refine hp.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hs)) ?_ (mem_image_of_mem _ a)
    rintro w ⟨x, hx, rfl⟩
    have h := connectedComponentIn_subset _ _ hx
    exact out F x h.1 h.2
  have j := QuantumZipper.CA.Topo.janiszewski (Acpt.union (Bc F₁ h₁)) (Acpt.union (Bc F₂ h₂))
    (hinter ▸ hAc.union 1 h1A h1B hIpre) (a := N36_3.toDisk s) (b := N36_3.toDisk o)
    (by rintro (h | h); exacts [out F₁ s hs₁.1 hs₁.2 h, out F₂ s hs₂.1 hs₂.2 h])
    (by rintro (h | h); exacts [out F₁ o ho₁.1 ho₁.2 h, out F₂ o ho₂.1 ho₂.2 h])
    (comp F₁ a₁ hs₁) (comp F₂ a₂ hs₂)
  set K := connectedComponentIn ((Ann ∪ B F₁) ∪ (Ann ∪ B F₂))ᶜ (N36_3.toDisk s) with hK
  have sK : N36_3.toDisk s ∈ K := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, j⟩)
  have Ksub : K ⊆ ((Ann ∪ B F₁) ∪ (Ann ∪ B F₂))ᶜ := connectedComponentIn_subset _ _
  have Kball : K ⊆ ball (0 : ℂ) 1 := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
      (isClosed_closedBall (x := (0 : ℂ)) (ε := 2)).isOpen_compl ?_ (fun w hw => ?_)
      ⟨_, sK, mem_ball_zero_iff.2 (toDisk_ball hs₁.1)⟩
    · refine disjoint_left.2 fun w hw h => h ?_
      exact closedBall_subset_closedBall one_le_two (ball_subset_closedBall hw)
    · rcases lt_or_ge ‖w‖ 1 with h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · refine Or.inr fun h2 => Ksub hw (Or.inl (Or.inl ((annmem w).2 ⟨h, ?_⟩)))
        rwa [mem_closedBall, dist_zero_right] at h2
  have Kc : IsPreconnected (N7_4.cayley '' K) :=
    isPreconnected_connectedComponentIn.image _
      (N7_4.continuousOn_cayley.mono (Kball.trans ball_subset_closedBall))
  have es : N7_4.cayley (N36_3.toDisk s) = s := N36_3.cayley_toDisk (subset_closure hs₁.1)
  have eo : N7_4.cayley (N36_3.toDisk o) = o := N36_3.cayley_toDisk (subset_closure ho₁.1)
  refine Kc.subset_connectedComponentIn ⟨_, sK, es⟩ ?_ ⟨_, j, eo⟩
  rintro x ⟨w, hw, rfl⟩
  have hb := Kball hw
  refine ⟨N7_4.cayley_mapsTo_half (mem_ball_zero_iff.1 hb), ?_⟩
  rintro (h | h)
  · exact Ksub hw (Or.inl (Or.inr ⟨ball_subset_closedBall hb, h⟩))
  · exact Ksub hw (Or.inr (Or.inr ⟨ball_subset_closedBall hb, h⟩))

/-! ### Levels -/

/-- The part of the half plane on one side of a level. -/
def lev (σ d : ℝ) : Set Sph := {z | z ∈ half ∧ σ * level z < d}

theorem lev_eq (σ d : ℝ) :
    lev σ d = (fun w : ℂ => pt (Complex.exp w)) '' {w | 0 < w.im ∧ w.im < Real.pi ∧ σ * w.re < d} := by
  have hl : ∀ w : ℂ, level (pt (Complex.exp w)) = w.re := fun w => by
    show Real.log ‖Complex.exp w‖ = w.re
    rw [Complex.norm_exp, Real.log_exp]
  apply Subset.antisymm
  · rintro z ⟨⟨v, hv, rfl⟩, h⟩
    have hv0 : v ≠ 0 := fun e => by rw [e] at hv; exact lt_irrefl (0 : ℝ) hv
    refine ⟨Complex.log v, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [Complex.log_im]
      exact (Complex.arg_nonneg_iff.2 (le_of_lt hv)).lt_of_ne fun e =>
        (ne_of_gt hv) (Complex.arg_eq_zero_iff.1 e.symm).2
    · rw [Complex.log_im]
      exact (Complex.arg_le_pi v).lt_of_ne fun e => (ne_of_gt hv) (Complex.arg_eq_pi_iff.1 e).2
    · rw [Complex.log_re]
      exact h
    · show pt _ = pt v
      rw [Complex.exp_log hv0]
  · rintro z ⟨w, ⟨h0, h1, h2⟩, rfl⟩
    refine ⟨⟨_, ?_, rfl⟩, by rwa [hl]⟩
    show 0 < (Complex.exp w).im
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h0 h1)

theorem lev_preconnected (σ d : ℝ) : IsPreconnected (lev σ d) := by
  rw [lev_eq]
  refine (Convex.isPreconnected ?_).image _ (OnePoint.continuous_coe.comp Complex.continuous_exp).continuousOn
  have e : {w : ℂ | 0 < w.im ∧ w.im < Real.pi ∧ σ * w.re < d} =
      Complex.imLm ⁻¹' Ioo 0 Real.pi ∩ (σ • Complex.reLm) ⁻¹' Iio d := by
    ext w
    exact and_assoc.symm
  rw [e]
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Iio _).linear_preimage _)

theorem lev_open (σ d : ℝ) : IsOpen (lev σ d) := by
  have e : lev σ d = pt '' {w : ℂ | 0 < w.im ∧ σ * Real.log ‖w‖ < d} := by
    apply Subset.antisymm
    · rintro z ⟨⟨v, hv, rfl⟩, h⟩
      exact ⟨v, ⟨hv, h⟩, rfl⟩
    · rintro z ⟨v, ⟨hv, h⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, h⟩
  rw [e]
  refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
  have h1 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ContinuousOn.isOpen_inter_preimage (f := fun w : ℂ => σ * Real.log ‖w‖) ?_ h1 isOpen_Iio
  refine continuousOn_const.mul (ContinuousOn.log continuous_norm.continuousOn fun w hw => ?_)
  refine norm_ne_zero_iff.2 fun k => ?_
  rw [k] at hw
  exact lt_irrefl (0 : ℝ) hw

/-! ### The labels -/

variable {J : Junction} {κ : Shape}

theorem piece_staged (hJ : J.OK) {t : Side} {P : Piece} (h : J.flank κ t = some P) :
    ∀ c ∈ P.K, Staged J.e J.L c := by
  have of : ∀ κ' : Shape, J.allows κ' → J.box κ' = P → ∀ c ∈ P.K, Staged J.e J.L c := by
    intro κ' hκ' e c hc
    obtain ⟨-, -, -, -, -, -, -, h⟩ := box_facts hJ hκ'
    exact (h c (e.symm ▸ hc)).2
  cases κ with
  | free => cases h
  | redraw =>
    change (if J.e.wallValue (J.p.wall t) ≠ 0 then some (J.edgePiece t) else none) = some P at h
    split_ifs at h with hs
    obtain rfl := Option.some.inj h
    exact of (.walk t) hs rfl
  | walk s =>
    change (if t = s then none else some J.midPiece) = some P at h
    split_ifs at h with hts
    obtain rfl := Option.some.inj h
    exact of .redraw trivial rfl

theorem box_off (hJ : J.OK) : 0 ≤ (J.box κ).off ∧ (J.box κ).off ≤ J.L := by
  have hL := hJ.pos
  have ha1 : (J.a : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
  have hmax : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  cases κ with
  | walk s => exact ⟨mul_nonneg (Nat.cast_nonneg _) hL.le, mul_le_of_le_one_left hL.le hmax⟩
  | redraw => exact ⟨mul_nonneg (Nat.cast_nonneg _) hL.le, mul_le_of_le_one_left hL.le ha1⟩
  | free => exact ⟨mul_nonneg (Nat.cast_nonneg _) hL.le, mul_le_of_le_one_left hL.le ha1⟩

theorem hull_deep (hJ : J.OK) {D : ℝ} {p : Sph} (hp : p ∈ half) (hc : p ∈ hull J κ D) :
    D - 9 / 2 * J.L < J.e.sign * level p := by
  by_contra hcon
  have h : J.e.sign * level p ≤ D - 9 / 2 * J.L := not_lt.1 hcon
  have hL := hJ.pos
  rcases hc with hc | hb
  · exact notMem_closure_near J.e hp (by linarith) hc
  obtain ⟨t, ht⟩ := mem_iUnion.1 hb
  unfold behind at ht
  cases hfl : J.flank κ t with
  | none =>
    rw [hfl] at ht
    have : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
    exact notMem_closure_near J.e hp (by linarith) ht.2
  | some P =>
    rw [hfl] at ht
    obtain ⟨q, hq, e⟩ := ht
    obtain ⟨hB, hA, hbv, ⟨n, hT⟩, h0, -⟩ := flank_facts hJ hfl
    have hqh : q ∈ half := (dilation_exp_mem_half _ q).1 (e ▸ hp)
    have hdq : J.e.sign * level q < -(4 * J.L) := by
      have h1 := depth_dil J.e (D + P.off) hqh
      rw [e] at h1
      linarith
    rcases hq with ⟨z, hz, ez⟩ | hq
    · have hqa : q ∈ P.X.B.area := ⟨z, hz.1, ez⟩
      have := (depth_box J.e hB hA hqa).1
      linarith
    · refine notMem_closure_near J.e hqh hdq (closure_minimal ?_ isClosed_closure hq)
      refine iUnion₂_subset fun r hr s hs => subset_closure ?_
      obtain ⟨i, hi, hsi⟩ := mem_patch hbv hr.2.2.2.1 hs
      exact hT.banks i hi ⟨hsi, hr.1 hs⟩

theorem turn_goal (e : End) : e.turn (pt 0) = pt 0 ∨ e.turn (pt 0) = pole := by
  cases e
  · exact Or.inl rfl
  · refine Or.inr ?_
    show dilation (-1) (invert (pt 0)) = pole
    have h1 : invert (pt 0) = pole := if_pos rfl
    rw [h1]
    rfl

/-- A compact set off the end is off a neighbourhood of the end. -/
theorem away_from_goal (e : End) {T : Set Sph} (hT : IsCompact T) (hg : e.turn (pt 0) ∉ T) :
    ∃ M : ℝ, ∀ q ∈ e.near M, q ∉ T := by
  have hopen : IsOpen (pt ⁻¹' (e.turn '' T)ᶜ) :=
    ((hT.image (continuous_turn e)).isClosed.isOpen_compl).preimage OnePoint.continuous_coe
  have h0 : (0 : ℂ) ∈ pt ⁻¹' (e.turn '' T)ᶜ := by
    rintro ⟨q, hq, h⟩
    apply hg
    have : q = e.turn (pt 0) := by rw [← h, turn_turn_end]
    exact this ▸ hq
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hopen 0 h0
  refine ⟨-Real.log r, fun q hq hqT => ?_⟩
  have hq' : low (- -Real.log r) (e.turn q) := hq
  rw [neg_neg] at hq'
  have key : ∀ v : ℂ, ‖v‖ < r → e.turn q = pt v → False := fun v hv e' =>
    hb (mem_ball_zero_iff.2 hv) ⟨q, hqT, e'⟩
  rcases hq' with h | ⟨hne, hlv⟩
  · exact key 0 (by simpa using hr) h
  · obtain ⟨v, hv⟩ : ∃ v : ℂ, e.turn q = pt v := by
      induction hz : e.turn q using OnePoint.rec with
      | infty => exact absurd hz hne
      | coe v => exact ⟨v, rfl⟩
    refine key v ?_ hv
    rw [hv] at hlv
    change Real.log ‖v‖ < Real.log r at hlv
    by_cases hv0 : v = 0
    · simpa [hv0] using hr
    · exact (Real.log_lt_log_iff (norm_pos_iff.2 hv0) hr).1 hlv

/-! ### The start of a flank -/

theorem run_ofFun_ends {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    (Curve.ofFun F).run 0 = F 0 ∧ (Curve.ofFun F).run 1 = F 1 := by
  obtain ⟨φ, -, -, -, h0, h1, -, h⟩ := N11_1FinFin.clock_exists hF
  have a := h 0 N11_3Fin.I0
  have b := h 1 N11_3Fin.I1
  rw [h0] at a
  rw [h1] at b
  exact ⟨a, b⟩

theorem outward_run_zero (e : End) (c : Curve) (m : ℝ) (hc : halfChord c) :
    (e.outward (zoomEnd J.e m c)).run 0 ∉ half := by
  have hcont : ContinuousOn (dilation (Real.exp (-(J.e.sign * m))) ∘ c.run) unitInterval :=
    (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp_continuousOn (N11_3Fin.run_cont c)
  have h0 : c.run 0 = pt 0 := hc.1
  have h1 : c.run 1 = pole := hc.2.1
  have nh : ∀ y : Sph, y ∈ half → dilation (Real.exp (J.e.sign * m)) y ∈ half := fun y hy =>
    (dilation_exp_mem_half _ _).2 hy
  set f := zoomEnd J.e m c with hf
  have e0 : f.run 0 = dilation (Real.exp (-(J.e.sign * m))) (pt 0) := by
    have := (run_ofFun_ends hcont).1
    rw [Function.comp_apply, h0] at this
    exact this
  have e1 : f.run 1 = dilation (Real.exp (-(J.e.sign * m))) pole := by
    have := (run_ofFun_ends hcont).2
    rw [Function.comp_apply, h1] at this
    exact this
  have np : ∀ y : Sph, y ∉ half → dilation (Real.exp (-(J.e.sign * m))) y ∉ half := fun y hy h =>
    hy ((dilation_exp_mem_half _ _).1 h)
  have h00 : pt 0 ∉ half := by
    rintro ⟨z, hz, e⟩
    have : z = 0 := OnePoint.coe_injective e
    have h : (0 : ℝ) < z.im := hz
    rw [this, Complex.zero_im] at h
    exact lt_irrefl _ h
  have hpp : pole ∉ half := fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
  unfold End.outward
  split
  · rw [e0]; exact np _ h00
  · have hr : f.rev.run 0 = f.run 1 := by
      have hg : ContinuousOn (fun s => f.run (1 + (0 - 1) * s)) unitInterval :=
        (N11_3Fin.run_cont f).comp (by fun_prop) fun s hs => by
          constructor <;> linarith [hs.1, hs.2]
      have := (run_ofFun_ends hg).1
      simp only [mul_zero, add_zero] at this
      exact this
    rw [hr, e1]; exact np _ hpp

theorem flank_start (hJ : J.OK) {t : Side} {D H : ℝ} {c : Curve} (hc : halfChord c) (hH : H ≤ D + J.L)
    (hf : J.flankOK (J.flank κ t) t D H c) :
    ∃ α : Set Sph, α ⊆ c.trace ∧ IsPreconnected α ∧ IsClosed α ∧ (α.Nonempty → (α ∩ halfᶜ).Nonempty) ∧
      (∀ q ∈ α, q ∈ half → D - 10 * J.L ≤ J.e.sign * level q) ∧
      ∀ q ∈ c.trace, q ∈ half → D - 5 * J.L < J.e.sign * level q → q ∈ α := by
  have hL := hJ.pos
  cases hfl : J.flank κ t with
  | none =>
    rw [hfl] at hf
    refine ⟨∅, empty_subset _, isPreconnected_empty, isClosed_empty, fun h => absurd h not_nonempty_empty,
      fun q hq => absurd hq (notMem_empty q), fun q hq hqh hd => ?_⟩
    have hn : q ∈ J.e.near (H - 20 * J.L) := (mem_near_iff _ _ hqh).2 (by linarith)
    exact absurd hqh (N10_9Fin.ray_not_half (hf ⟨hq, hn⟩))
  | some P =>
    rw [hfl] at hf
    obtain ⟨hU, hS⟩ := hf
    obtain ⟨hB, -, hbv, ⟨n, hT⟩, h0, h1⟩ := flank_facts hJ hfl
    set m := D + P.off with hm
    set f := zoomEnd J.e m c with hfd
    set z := J.e.outward f with hz
    have hzc := N11_3Fin.run_cont z
    obtain ⟨T, σ, cut, -, -⟩ := N11_3Fin.exists_cut hB z
    have hσ : σ ∈ unitInterval := ⟨cut.σ_mem.1, cut.σ_mem.2.trans cut.T_mem.2⟩
    set g := P.X.B.fromV z with hg
    have eg : g = N11_3Fin.seg z.run σ 1 := by
      rw [hg]
      unfold EndBox.fromV
      rw [cut.toV]
      have h := N11_3Fin.seg_after (F := z.run) hzc N11_3Fin.I0 N11_3Fin.I1 hσ
      rw [← N11_3Fin.seg_run z, show (0 : ℝ) + (1 - 0) * σ = σ by ring] at h
      exact h
    set F : ℝ → Sph := fun x => z.run (σ + (1 - σ) * x) with hF
    have hFc : ContinuousOn F unitInterval := N11_3Fin.seg_cont hzc hσ N11_3Fin.I1
    obtain ⟨φ, φm, -, φI, φ0, φ1, -, φrun⟩ := N11_1FinFin.clock_exists hFc
    have hgr : ∀ x ∈ unitInterval, g.run (φ x) = F x := fun x hx => by
      rw [eg]; exact φrun x hx
    obtain ⟨τ, hτ, hK, hτ20, hτ15⟩ : ∃ τ ∈ unitInterval, g.part 0 τ ∈ P.K ∧
        g.run τ ∉ J.e.near (-(20 * J.L)) ∧ ∀ u ∈ Icc τ 1, g.run u ∉ J.e.near (-(15 * J.L)) := hS
    have nmono : ∀ {a b : ℝ}, a ≤ b → ∀ q : Sph, q ∈ J.e.near b → q ∈ J.e.near a := by
      intro a b hab q hq
      rcases hq with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, h'.trans_le (by linarith)⟩
    set S : Set Sph := (J.e.near (-(10 * J.L)))ᶜ with hSd
    have hScl : IsClosed S := (isOpen_endNear _ _).isClosed_compl
    set A : Set ℝ := Icc σ 1 ∩ z.run ⁻¹' S with hA
    have hAc : IsClosed A := (hzc.mono (Icc_subset_Icc hσ.1 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc hScl
    have hA1 : (1 : ℝ) ∈ A := by
      refine ⟨⟨hσ.2, le_rfl⟩, fun h => ?_⟩
      have e1 : g.run 1 = z.run 1 := by
        have := hgr 1 N11_3Fin.I1
        rw [φ1] at this
        rw [this, hF]
        congr 1; ring
      exact hτ15 1 ⟨hτ.2, le_rfl⟩ (e1 ▸ nmono (by linarith) _ h)
    have hAb : BddBelow A := ⟨σ, fun x hx => hx.1.1⟩
    set θ := sInf A with hθ
    have hθA : θ ∈ A := hAc.csInf_mem ⟨1, hA1⟩ hAb
    have hθ1 : θ ∈ unitInterval := ⟨hσ.1.trans hθA.1.1, hθA.1.2⟩
    set mD := dilation (Real.exp (J.e.sign * m)) with hmD
    have mDc : Continuous mD := N17_2Rev.continuous_dilation (Real.exp_pos _)
    have ztr : z.trace = dilation (Real.exp (-(J.e.sign * m))) '' c.trace := by
      have h1 : f.trace = dilation (Real.exp (-(J.e.sign * m))) '' c.trace :=
        N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
      rw [← h1, hz]
      unfold End.outward
      split
      · rfl
      · exact N14_1.trace_rev_eq _
    have back : ∀ y : Sph, mD (dilation (Real.exp (-(J.e.sign * m))) y) = y := fun y => by
      rw [hmD, Real.exp_neg]
      exact N5_3Fin.dil_dil (Real.exp_pos _).ne' y
    have memc : ∀ s ∈ unitInterval, mD (z.run s) ∈ c.trace := by
      intro s hs
      have : z.run s ∈ z.trace := ⟨s, hs, rfl⟩
      rw [ztr] at this
      obtain ⟨y, hy, e⟩ := this
      rw [← e, back]
      exact hy
    have Iθ : Icc 0 θ ⊆ unitInterval := Icc_subset_Icc le_rfl hθ1.2
    set α := mD '' (z.run '' Icc 0 θ) with hα
    have hαc : IsCompact α := (isCompact_Icc.image_of_continuousOn (hzc.mono Iθ)).image mDc
    refine ⟨α, ?_, ?_, hαc.isClosed, fun _ => ?_, ?_, ?_⟩
    · rintro q ⟨y, ⟨s, hs, rfl⟩, rfl⟩
      exact memc s (Iθ hs)
    · exact (isPreconnected_Icc.image _ (hzc.mono Iθ)).image _ mDc.continuousOn
    · refine ⟨mD (z.run 0), mem_image_of_mem _ (mem_image_of_mem _ ⟨le_rfl, hθ1.1⟩), fun h => ?_⟩
      exact outward_run_zero J.e c m hc ((dilation_exp_mem_half _ _).1 h)
    · rintro q ⟨y, ⟨s, hs, rfl⟩, rfl⟩ hq
      have hy : z.run s ∈ half := (dilation_exp_mem_half _ _).1 hq
      rw [hmD, depth_dil J.e m hy]
      suffices -(10 * J.L) ≤ J.e.sign * level (z.run s) by linarith
      have early : ∀ u ∈ Icc 0 θ, u < θ → z.run u ∈ half → -(10 * J.L) < J.e.sign * level (z.run u) := by
        intro u hu huθ huh
        rcases le_or_gt u σ with huσ | huσ
        · have hv : z.run u ∈ (P.X.B.toV z).rev.trace := by
            rw [N14_1.trace_rev_eq, cut.toV, N11_3Fin.seg_trace hzc N11_3Fin.I0 hσ, uIcc_of_le hσ.1]
            exact ⟨u, ⟨hu.1, huσ⟩, rfl⟩
          obtain ⟨i, hi, hp⟩ := mem_patch hbv hU.2.2.2.2 hv
          have h4 : z.run u ∈ J.e.near (-(4 * J.L)) := hT.banks i hi ⟨hp, subset_closure huh⟩
          have := (mem_near_iff _ _ huh).1 h4
          linarith
        · have : z.run u ∉ S := fun h =>
            (csInf_le hAb ⟨⟨huσ.le, hu.2.trans hθ1.2⟩, h⟩ : θ ≤ u).not_gt huθ
          exact (mem_near_iff _ _ huh).1 (not_not.1 this)
      rcases hs.2.lt_or_eq with h | h
      · exact (early s hs h hy).le
      · by_contra hcon
        rw [not_le] at hcon
        have hbad : z.run s ∈ lev J.e.sign (-(10 * J.L)) := ⟨hy, hcon⟩
        have hθpos : 0 < θ := by
          refine hθ1.1.lt_of_ne fun e0 => ?_
          rw [h, ← e0] at hy
          exact outward_run_zero J.e c m hc hy
        have hcw := (hzc s (Iθ hs)).preimage_mem_nhdsWithin ((lev_open _ _).mem_nhds hbad)
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hcw
        set u := max (θ - ε / 2) 0 with hu
        have hu0 : 0 ≤ u := le_max_right _ _
        have huθ : u < θ := max_lt (by linarith) hθpos
        have hub : u ∈ ball s ε := by
          have : θ - ε / 2 ≤ u := le_max_left _ _
          rw [mem_ball, Real.dist_eq, h, abs_lt]
          constructor <;> linarith
        have hbu : z.run u ∈ lev J.e.sign (-(10 * J.L)) := hball ⟨hub, hu0, huθ.le.trans hθ1.2⟩
        have := early u ⟨hu0, huθ.le⟩ huθ hbu.1
        linarith [hbu.2]
    · intro q hq hqh hd
      set y := dilation (Real.exp (-(J.e.sign * m))) q with hy
      have hyz : y ∈ z.trace := ztr ▸ mem_image_of_mem _ hq
      obtain ⟨s, hs, es⟩ := hyz
      have hyh : y ∈ half := (dilation_exp_mem_half _ _).2 hqh
      have hyd : -(6 * J.L) < J.e.sign * level y := by
        have h := depth_dil J.e m hyh
        rw [← hmD, back q] at h
        linarith
      refine ⟨y, ⟨s, ⟨hs.1, ?_⟩, es⟩, back q⟩
      by_contra hsθ
      rw [not_le] at hsθ
      have hσ1 : 0 < 1 - σ := by linarith [hθA.1.1, hs.2]
      set xθ := (θ - σ) / (1 - σ) with hxθ
      set xs := (s - σ) / (1 - σ) with hxs
      have hxθI : xθ ∈ unitInterval :=
        ⟨div_nonneg (by linarith [hθA.1.1]) hσ1.le, (div_le_one hσ1).2 (by linarith [hθ1.2])⟩
      have hxsI : xs ∈ unitInterval :=
        ⟨div_nonneg (by linarith [hθA.1.1]) hσ1.le, (div_le_one hσ1).2 (by linarith [hs.2])⟩
      have hxle : xθ ≤ xs := div_le_div_of_nonneg_right (by linarith) hσ1.le
      have Fθ : F xθ = z.run θ := by
        show z.run (σ + (1 - σ) * xθ) = z.run θ
        rw [hxθ, mul_div_cancel₀ _ hσ1.ne', add_sub_cancel]
      have Fs : F xs = y := by
        show z.run (σ + (1 - σ) * xs) = y
        rw [hxs, mul_div_cancel₀ _ hσ1.ne', add_sub_cancel, es]
      set a := φ xθ with ha
      set b := φ xs with hb
      have haI : a ∈ unitInterval := φI hxθI
      have hbI : b ∈ unitInterval := φI hxsI
      have hab : a ≤ b := φm hxθI hxsI hxle
      have ga : g.run a = z.run θ := (hgr _ hxθI).trans Fθ
      have gb : g.run b = y := (hgr _ hxsI).trans Fs
      have not10 : z.run θ ∉ J.e.near (-(10 * J.L)) := hθA.2
      rcases le_or_gt τ b with hτb | hbτ
      · refine hτ15 b ⟨hτb, hbI.2⟩ ?_
        rw [gb]
        exact (mem_near_iff _ _ hyh).2 (by linarith)
      · have hτ0 : 0 < τ := lt_of_le_of_lt hbI.1 hbτ
        set G : ℝ → Sph := fun x => g.run (0 + (τ - 0) * x) with hG
        have hGc : ContinuousOn G unitInterval := N11_3Fin.seg_cont (N11_3Fin.run_cont g) N11_3Fin.I0 hτ
        obtain ⟨χ, χm, -, χI, -, -, -, χrun⟩ := N11_1FinFin.clock_exists hGc
        have hstage := (piece_staged hJ hfl _ hK).2
        set u := a / τ with hu
        set v := b / τ with hv
        have huI : u ∈ unitInterval := ⟨div_nonneg haI.1 hτ0.le, (div_le_one hτ0).2 (hab.trans hbτ.le)⟩
        have hvI : v ∈ unitInterval := ⟨div_nonneg hbI.1 hτ0.le, (div_le_one hτ0).2 hbτ.le⟩
        have huv : u ≤ v := div_le_div_of_nonneg_right hab hτ0.le
        have ru : (g.part 0 τ).run (χ u) = z.run θ := by
          rw [show g.part 0 τ = Curve.ofFun G from rfl, χrun u huI]
          show g.run (0 + (τ - 0) * u) = z.run θ
          rw [hu, zero_add, sub_zero, mul_div_cancel₀ _ hτ0.ne', ga]
        have rv : (g.part 0 τ).run (χ v) = y := by
          rw [show g.part 0 τ = Curve.ofFun G from rfl, χrun v hvI]
          show g.run (0 + (τ - 0) * v) = y
          rw [hv, zero_add, sub_zero, mul_div_cancel₀ _ hτ0.ne', gb]
        have h := hstage (χ u) (χI huI) (χ v) (χI hvI) (χm huI hvI huv)
          (by rw [ru]; exact fun h => not10 (nmono (by linarith) _ h))
        rw [rv] at h
        exact h ((mem_near_iff _ _ hyh).2 (by linarith))

/-! ### The trimmed flanks -/

theorem cut_off_ends (hJ : J.OK) {t : Side} {D : ℝ} {p : Sph} (h : p ∈ cutOf J κ t D) : p ≠ pt 0 ∧ p ≠ pole := by
  unfold cutOf at h
  cases e : J.flank κ t with
  | none =>
    rw [e] at h
    exact ⟨fun hp => h.2 (Or.inl hp), fun hp => h.1 (Or.inl hp)⟩
  | some P =>
    rw [e] at h
    obtain ⟨hB, -⟩ := flank_facts hJ e
    obtain ⟨q, ⟨w, hw, ew⟩, eq⟩ := h
    have hq : q ∈ half := hB.2.2 ⟨w, hw.1, ew⟩
    have hp : p ∈ half := eq ▸ (dilation_exp_mem_half _ _).2 hq
    obtain ⟨z, hz, ez⟩ := hp
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have : z = 0 := OnePoint.coe_injective (ez.trans h0)
      have h : (0 : ℝ) < z.im := hz
      rw [this, Complex.zero_im] at h
      exact lt_irrefl _ h
    · exact OnePoint.coe_ne_infty z (ez.trans h0)

/-- The part of a simple chord between two of its points away from the ends contains neither end. -/
theorem between_off_ends {c : Curve} (hs : c.Simple) (hc : halfChord c) (g : PairOfCuts)
    (h : ∀ e : End, (c.cutTo e (g e)).finish ∈ c.trace ∧ (c.cutTo e (g e)).finish ≠ pt 0 ∧
      (c.cutTo e (g e)).finish ≠ pole) {q : Sph} (hq : q = pt 0 ∨ q = pole) :
    q ∉ (c.betweenCuts g).trace := by
  intro hmem
  have key : ∀ e : End, c.firstTime {(c.cutTo e (g e)).finish} ∈ unitInterval ∧
      c.run (c.firstTime {(c.cutTo e (g e)).finish}) = (c.cutTo e (g e)).finish := by
    intro e
    refine ⟨N15_3G1Cut.firstTime_mem c _, ?_⟩
    obtain ⟨u, hu, eu⟩ := (h e).1
    have hne : {s ∈ unitInterval | c.run s ∈ ({(c.cutTo e (g e)).finish} : Set Sph)}.Nonempty := ⟨u, hu, eu⟩
    have hcl : IsClosed {s ∈ unitInterval | c.run s ∈ ({(c.cutTo e (g e)).finish} : Set Sph)} :=
      (N11_3Fin.run_cont c).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hbd : BddBelow {s ∈ unitInterval | c.run s ∈ ({(c.cutTo e (g e)).finish} : Set Sph)} :=
      ⟨0, fun s hs => hs.1.1⟩
    have hm := hcl.csInf_mem hne hbd
    have e1 : c.firstTime {(c.cutTo e (g e)).finish} =
        sInf {s ∈ unitInterval | c.run s ∈ ({(c.cutTo e (g e)).finish} : Set Sph)} := by
      unfold Curve.firstTime
      rw [csInf_insert hbd hne]
      exact min_eq_right hm.1.2
    rw [e1]
    exact hm.2
  obtain ⟨ab, rb⟩ := key .bottom
  obtain ⟨at', rt⟩ := key .top
  set a := c.firstTime {(c.cutTo .bottom (g .bottom)).finish} with ha
  set b := c.firstTime {(c.cutTo .top (g .top)).finish} with hb
  have e : (c.betweenCuts g).trace = c.run '' uIcc a b := by
    show (N11_3Fin.seg c.run a b).trace = _
    exact N11_3Fin.seg_trace (N11_3Fin.run_cont c) ab at'
  rw [e] at hmem
  obtain ⟨u, hu, eu⟩ := hmem
  have huI : u ∈ unitInterval := uIcc_subset_Icc ab at' hu
  have hend : u = 0 ∨ u = 1 := by
    rcases hq with rfl | rfl
    · exact Or.inl (hs huI N11_3Fin.I0 (eu.trans hc.1.symm))
    · exact Or.inr (hs huI N11_3Fin.I1 (eu.trans hc.2.1.symm))
  have : u = a ∨ u = b := by
    rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hend with h | h
      · exact Or.inl (le_antisymm (h ▸ ab.1) h1)
      · exact Or.inr (le_antisymm h2 (h ▸ at'.2))
    · rcases hend with h | h
      · exact Or.inr (le_antisymm (h ▸ at'.1) h1)
      · exact Or.inl (le_antisymm h2 (h ▸ ab.2))
  have contra : ∀ e : End, (c.cutTo e (g e)).finish = q → False := by
    intro e he
    rcases hq with h0 | h0
    · exact (h e).2.1 (he.trans h0)
    · exact (h e).2.2 (he.trans h0)
  rcases this with h1 | h1
  · exact contra .bottom (rb.symm.trans (h1 ▸ eu))
  · exact contra .top (rt.symm.trans (h1 ▸ eu))

end FarPf

open FarPf

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
  {x₀ x : MidChord} {R : MidRec → Curve} {Φ : MidRec → SphereMap}

/-- The closings of the first end are behind the cuts of the first end. -/
theorem closing_first (E : MidChord.Ends J₀ J₁)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (t : Side) :
    closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ κ x).2.1 t) ⊆ hull J₀ κ x.D₀ := by
  have f₀ := h.base.flanks₀ t
  have f := ok.flanks₀ t
  have hJ := E.ok₀
  have hB := flankBoxes hJ κ
  cases hfk : J₀.flank κ t with
  | none =>
    unfold closing
    rw [hfk]
    exact empty_subset _
  | some P =>
    have har : ∀ Q, J₀.flank κ t = some Q → Q.X.B.area ⊆ band 0 (J₀.L / 2) ∧ 0 ≤ Q.off := by
      intro Q hQ
      obtain ⟨-, hA, -, -, h0, -⟩ := flank_facts hJ hQ
      exact ⟨hA, h0⟩
    refine closing_hull hJ hB har (h.simple t).1 (h.simple t).2 f₀ (hs t).1 (hs t).2 f ?_
    have hf := f
    rw [hfk] at hf
    obtain ⟨hPB, -⟩ := flank_facts hJ hfk
    obtain ⟨θ, y, hθ, -, -⟩ := used_cut hPB (hs t).1 (hs t).2 hf.1
    have e : cutOf J₀ κ t x.D₀ = P.X.gate J₀.e (x.D₀ + P.off) := by
      unfold cutOf
      rw [hfk]
    have hZ : IsClosed (cutOf J₀ κ t x.D₀) := e ▸ isClosed_gate hPB _ _
    have hne : ((x.c t).trace ∩ cutOf J₀ κ t x.D₀).Nonempty := by
      have htr : (J₀.e.outward (x.c t)).trace = (x.c t).trace := by
        unfold End.outward
        split
        · rfl
        · exact N14_1.trace_rev_eq _
      refine ⟨(J₀.e.outward (x.c t)).run θ, ?_, e ▸ hθ.hit⟩
      rw [← htr]
      exact ⟨θ, Ioo_subset_Icc_self hθ.mem, rfl⟩
    have h1 := finish_cutTo J₀.e hZ hne
    set g : PairOfCuts := fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁ with hg
    have g0 : g J₀.e = cutOf J₀ κ t x.D₀ := if_pos rfl
    have h2 := cutPoint_betweenCuts J₀.e (x.c t) g (by rw [g0]; exact h1.2)
    rw [g0] at h2
    exact h2

/-- Each trimmed flank with its closing at the first end hangs from the wall. -/
theorem flank_closing_wall (E : MidChord.Ends J₀ J₁)
    (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (t : Side) :
    ((((trim J₀ J₁ κ x).2.1 t).trace ∪ closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t ((trim J₀ J₁ κ x).2.1 t)) ∩ halfᶜ).Nonempty := by
  have hJ := E.ok₀
  have hL := hJ.pos
  cases hfk : J₀.flank κ t with
  | some P =>
    obtain ⟨q, hq, hqh⟩ := endRay_meets_compl J₀.e (farTail J₀ κ (x₀.c t) x₀.D₀ t P).finish
    refine ⟨dilation (Real.exp (J₀.e.sign * (x.D₀ - x₀.D₀))) q, Or.inr ?_,
      fun h => hqh ((dilation_exp_mem_half _ _).1 h)⟩
    unfold closing
    rw [hfk]
    exact Or.inl (mem_image_of_mem _ (Or.inr hq))
  | none =>
    have f := ok.flanks₀ t
    have hm := meets_cutOf (hs t).1 f
    have hcl : IsClosed (cutOf J₀ κ t x.D₀) := isClosed_cutOf (flankBoxes hJ κ) t x.D₀
    obtain ⟨hZ, htr⟩ := finish_cutTo J₀.e hcl hm
    set g : PairOfCuts := fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁ with hg
    have g0 : g J₀.e = cutOf J₀ κ t x.D₀ := if_pos rfl
    set A := ((x.c t).cutTo J₀.e (cutOf J₀ κ t x.D₀)).finish with hA
    have hcp : cutPoint J₀.e ((x.c t).betweenCuts g) = A := by
      have := cutPoint_betweenCuts J₀.e (x.c t) g (by rw [g0]; exact htr)
      rwa [g0] at this
    have hmem : A ∈ ((trim J₀ J₁ κ x).2.1 t).trace := by
      show A ∈ ((x.c t).betweenCuts g).trace
      rw [← hcp]
      exact cutPoint_mem_trace _ _
    refine ⟨A, Or.inl hmem, fun hAh => ?_⟩
    have hZ' : A ∈ atLevel (J₀.e.sign * J₀.deep x.D₀) := by
      unfold cutOf at hZ
      rw [hfk] at hZ
      exact hZ
    obtain ⟨hp0, hpp⟩ := cut_off_ends hJ hZ
    have hlv : level A = J₀.e.sign * J₀.deep x.D₀ := by
      have a : ¬ J₀.e.sign * J₀.deep x.D₀ < level A := fun h => hZ'.1 (Or.inr ⟨hp0, h⟩)
      have b : ¬ level A < J₀.e.sign * J₀.deep x.D₀ := fun h => hZ'.2 (Or.inr ⟨hpp, h⟩)
      exact le_antisymm (not_lt.1 a) (not_lt.1 b)
    have hd : J₀.e.sign * level A = J₀.deep x.D₀ := by
      rw [hlv]
      cases J₀.e <;> simp [End.sign]
    have hoff : (J₀.box κ).off ≤ ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L := by
      have ham : (J₀.a : ℝ) ≤ ((max J₀.a J₀.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      cases κ with
      | walk s => exact le_rfl
      | redraw => exact mul_le_mul_of_nonneg_right ham hL.le
      | free => exact mul_le_mul_of_nonneg_right ham hL.le
    have hnear : A ∈ J₀.e.near (x.height₀ J₀ κ - 20 * J₀.L) := by
      refine (mem_near_iff _ _ hAh).2 ?_
      rw [hd]
      unfold Junction.deep MidChord.height₀
      linarith
    rw [hfk] at f
    exact N10_9Fin.ray_not_half (f ⟨htr, hnear⟩) hAh

/-- **The far end.** -/
theorem far_mem (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (N : ℕ) :
    ∀ᶠ w in 𝓝[half] pole, (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)).f w ∈
      connectedComponentIn ((farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)).region \
        ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) (basePt J₀ J₁ κ phys x) := by
  obtain ⟨baseq, -, hsame, -⟩ := trimRegion_base E hκ₀ hroom h ok hs N
  set a := farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x) with ha
  set z := trim J₀ J₁ κ x with hz
  set G : Set Sph := regionCut J₀ J₁ κ x₀ R x with hG
  set p : Sph := basePt J₀ J₁ κ phys x with hp
  set γ : Set Sph := ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse with hγ
  have g := h.gates x ok hs
  have hd := h.done x ok hs
  have hn := h.normal x ok hs
  have hL := E.ok₀.pos
  have hscale := E.scale
  have hF₀ := flankBoxes E.ok₀ κ
  have hF₁ := flankBoxes E.ok₁ κ
  have : Finite Side :=
    Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  have hsign : J₁.e.sign = -J₀.e.sign := by
    have ho := E.other
    cases h0 : J₀.e <;> cases h1 : J₁.e <;> rw [h0, h1] at ho <;> first | exact absurd rfl ho | simp [End.sign]
  have hδ : ∀ q : Sph, J₁.e.sign * level q = -(J₀.e.sign * level q) := fun q => by rw [hsign, neg_mul]
  have off₀ := box_off (κ := κ) E.ok₀
  have off₁ := box_off (κ := κ) E.ok₁
  have hsum : 38 * J₀.L ≤ x.D₀ + x.D₁ := by
    have h1 := ok.apart
    unfold MidChord.height₀ MidChord.height₁ at h1
    linarith [off₀.2, off₁.2]
  set D := dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) with hD
  -- the pieces of the cut
  set T : Set Sph := ⋃ t, (z.2.1 t).trace with hT
  set Mb : Set Sph := D '' midBase (J₀.box κ).F.box (R z) (x.cross J₀ κ) with hMb
  set C₀ : Set Sph := ⋃ t, closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t (z.2.1 t) with hC₀
  set C : Set Sph := closings J₀ J₁ κ x₀ z with hC
  have htr : ∀ t, (z.2.1 t).trace ⊆ (x.c t).trace := fun t => trim_flank_subset t
  have hC₀C : C₀ ⊆ C := iUnion_mono fun t => subset_union_left
  have hGe : G = halfᶜ ∪ T ∪ Mb ∪ C := rfl
  have Tc : IsCompact T := isCompact_iUnion fun t => isCompact_trace _
  have hbox : (J₀.box κ).F.box.valid := (box_facts E.ok₀ hκ₀).2.2.2.2.2.1.1
  have hMbH := (hangs_midBase hbox hd.fit.first hd.fit.joinR hd.fit.joinx).dilate
    (Real.exp_pos (J₀.e.sign * x.height₀ J₀ κ))
  have Mbc : IsCompact Mb := hMbH.compact
  have γc : IsClosed γ := by
    refine isClosed_iUnion_of_finite fun i => ?_
    have hsub : transverse ⊆ withRails := fun w hw => hw.1
    exact (isCompact_transverse.image_of_continuousOn ((g.clear i).cont.mono hsub)).isClosed
  have C₀c : IsClosed C₀ := isClosed_iUnion_of_finite fun t => (isCompact_closing hF₀ _ _ _ _ _).isClosed
  have Cc : IsClosed C := (isCompact_closings hF₀ hF₁ x₀ z).isClosed
  -- the path
  have hPsplit := cross_subset_path E.ok₀ hκ₀ ok
  have crossP : D '' (x.cross J₀ κ).trace ⊆ x.P.trace := hPsplit ▸ subset_union_right
  have Pc : IsCompact x.P.trace := isCompact_trace _
  have hPdepth : ∀ q ∈ x.P.trace, q ∈ half → x.D₀ - 5 * J₀.L < J₀.e.sign * level q := by
    intro q hq hqh
    have main : ∀ r : Sph, D r = q → -(5 * J₀.L) < J₀.e.sign * level r →
        x.D₀ - 5 * J₀.L < J₀.e.sign * level q := by
      intro r e hr
      have hrh : r ∈ half := (dilation_exp_mem_half _ r).1 (e ▸ hqh)
      have h1 := depth_dil J₀.e (x.height₀ J₀ κ) hrh
      rw [← hD, e] at h1
      rw [h1]
      unfold MidChord.height₀
      linarith [off₀.1]
    obtain ⟨-, -, hFbox, hFouter, hA, hv, hbv, -⟩ := box_facts E.ok₀ hκ₀
    rw [hPsplit] at hq
    rcases hq with ⟨r, hr, e⟩ | ⟨r, hr, e⟩
    · refine main r e ?_
      have hrh : r ∈ half := (dilation_exp_mem_half _ r).1 (e ▸ hqh)
      have hfol : (J₀.box κ).F.outer.follows ((J₀.box κ).F.box.toV (x.past J₀ κ)).rev := ok.front.2.2.2.1
      rw [hFouter] at hfol
      obtain ⟨⟨n, -, hTh⟩, -⟩ := box_facts E.ok₀ hκ₀
      obtain ⟨i, hi, hp⟩ := mem_patch hbv hfol (q := r) (by rw [N14_1.trace_rev_eq]; exact hr)
      have h4 : r ∈ J₀.e.near (-(4 * J₀.L)) := hTh.banks i hi ⟨hp, subset_closure hrh⟩
      have := (mem_near_iff _ _ hrh).1 h4
      linarith
    · refine main r e ?_
      obtain ⟨w, hw, ew⟩ := (cross_crosses E.ok₀ hκ₀ ok).2.2.2 hr
      have hra : r ∈ (J₀.box κ).F.box.area := ⟨w, hw.1.1, ew⟩
      have := (depth_box J₀.e hv.1 (hFbox ▸ hA) hra).1
      linarith
  -- the starts of the flanks
  have hstart := fun t => flank_start (κ := κ) E.ok₀ (t := t) (D := x.D₀) (H := x.height₀ J₀ κ) (c := x.c t)
    (hs t).1 (by unfold MidChord.height₀; linarith [off₀.2]) (ok.flanks₀ t)
  choose α αsub αpre αcl αwall αdeep αmem using hstart
  set H : Set Sph := halfᶜ ∪ x.P.trace ∪ ⋃ t, α t with hH
  have Hcl : IsClosed H :=
    (N15_3Acc.isClosed_compl_half.union Pc.isClosed).union (isClosed_iUnion_of_finite αcl)
  have hcompl : IsPreconnected halfᶜ := N15_3Acc.isConnected_compl_half.isPreconnected
  have Hpre : IsPreconnected H := by
    have h1 : IsPreconnected (halfᶜ ∪ ⋃ t, α t) := by
      have e : halfᶜ ∪ ⋃ t, α t = ⋃ t, (halfᶜ ∪ α t) := union_iUnion _ _
      rw [e]
      have z0 : pole ∈ halfᶜ := fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
      refine isPreconnected_iUnion ⟨pole, mem_iInter.2 fun _ => Or.inl z0⟩ fun t => ?_
      rcases (α t).eq_empty_or_nonempty with he | hne
      · rw [he, union_empty]; exact hcompl
      · obtain ⟨y, hy, hyc⟩ := αwall t hne
        exact hcompl.union y hyc hy (αpre t)
    obtain ⟨y, hyP, hyU⟩ : (x.P.trace ∩ (halfᶜ ∪ ⋃ t, α t)).Nonempty := by
      set s : Side := .left with hsd
      set t := departSide J₀.e s with ht
      set Bk : Set Sph := closure (x.d.f '' s.physicalRay) with hBk
      have hray : s.physicalRay ⊆ closure half := by
        rintro _ ⟨u, -, rfl⟩
        exact N14_1.mem_closure_half_of_im (by simp)
      have hraypre : IsPreconnected s.physicalRay := by
        have e : s.ray = Iio 0 := by
          ext u
          show 0 < s.sign * u ↔ u < 0
          rw [hsd]
          simp [Side.sign, Side.select]
        unfold Side.physicalRay
        rw [e]
        exact isPreconnected_Iio.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
      have hfc : ContinuousOn x.d.f (closure half) := ok.good.2.1.2
      have Bpre : IsPreconnected Bk := (hraypre.image _ (hfc.mono hray)).closure
      have hcr : closure s.physicalRay ⊆ closure half := closure_minimal hray isClosed_closure
      have himg : x.d.f '' closure s.physicalRay ⊆ Bk := (hfc.mono hcr).image_closure
      have Bsub : Bk ⊆ (x.c t).trace ∪ x.P.trace :=
        closure_minimal (ok.banks s) ((isCompact_trace _).union Pc).isClosed
      have ends : pt 0 ∈ closure s.physicalRay ∧ pole ∈ closure s.physicalRay := by
        have e : s.ray = Iio 0 := by
          ext u
          show 0 < s.sign * u ↔ u < 0
          rw [hsd]
          simp [Side.sign, Side.select]
        have hc : Continuous fun u : ℝ => realPt u := OnePoint.continuous_coe.comp Complex.continuous_ofReal
        constructor
        · have h0 : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by rw [closure_Iio]; exact Set.mem_Iic.2 le_rfl
          have h1 := image_closure_subset_closure_image (s := Iio (0 : ℝ)) hc (mem_image_of_mem _ h0)
          unfold Side.physicalRay
          rw [e]
          exact h1
        · have hlim : Tendsto (fun u : ℝ => realPt u) atBot (𝓝 pole) := by
            refine OnePoint.tendsto_coe_infty.comp ?_
            rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
            simp only [Complex.norm_real, Real.norm_eq_abs]
            exact tendsto_abs_atBot_atTop
          unfold Side.physicalRay
          rw [e]
          exact mem_closure_of_tendsto hlim ((eventually_lt_atBot 0).mono fun u hu => mem_image_of_mem _ hu)
      have tipB : x.P.finish ∈ Bk := by
        rw [← ok.tip]
        exact himg (mem_image_of_mem _ ends.1)
      have goalB : J₁.e.turn (pt 0) ∈ Bk := by
        rw [← ok.goal]
        exact himg (mem_image_of_mem _ ends.2)
      have tipP : x.P.finish ∈ x.P.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      have goalc : J₁.e.turn (pt 0) ∈ (x.c t).trace := by
        rcases turn_goal J₁.e with e | e
        · rw [e, ← (hs t).1.1]
          exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        · rw [e, ← (hs t).1.2.1]
          exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      obtain ⟨y, hyB, hyc, hyP⟩ := isPreconnected_closed_iff.1 Bpre (x.c t).trace x.P.trace
        (isCompact_trace _).isClosed Pc.isClosed Bsub ⟨_, goalB, goalc⟩ ⟨_, tipB, tipP⟩
      refine ⟨y, hyP, ?_⟩
      by_cases hyh : y ∈ half
      · exact Or.inr (mem_iUnion_of_mem t (αmem t y hyc hyh (hPdepth y hyP hyh)))
      · exact Or.inl hyh
    have e : H = (halfᶜ ∪ ⋃ t, α t) ∪ x.P.trace := by
      rw [hH, union_right_comm]
    rw [e]
    exact h1.union y hyU hyP (clump_trace x.P).connected.isPreconnected
  -- the region of the path's chord off the arcs
  obtain ⟨b₀, -, eb⟩ := ok.region
  have hreg : x.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) := eb ▸ connectedComponentIn_subset _ _
  have hregh : x.d.region ⊆ half := hreg.trans sdiff_subset
  have hregopen : IsOpen x.d.region := ok.good.2.1.1.2.1.1
  set KM := connectedComponentIn (x.d.region \ γ) p with hKM
  have hFsub : firstPart J₀ J₁ κ phys x ⊆ x.d.region \ firstCut J₀ J₁ κ phys x := connectedComponentIn_subset _ _
  have hpF : p ∈ firstPart J₀ J₁ κ phys x := g.first 0
  have hpre : p ∈ x.d.region \ γ := ⟨(hFsub hpF).1, fun h => (hFsub hpF).2 (Or.inl h)⟩
  have hpKM : p ∈ KM := mem_connectedComponentIn hpre
  have hFKM : firstPart J₀ J₁ κ phys x ⊆ KM :=
    connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)
  have KMsub : KM ⊆ x.d.region \ γ := connectedComponentIn_subset _ _
  have hfar : ∀ᶠ w in 𝓝[half] pole, x.d.f w ∈ KM := g.far₀
  -- the neighbourhood of the far end
  have hgoalT : J₁.e.turn (pt 0) ∉ T := by
    intro hm
    obtain ⟨t, ht⟩ := mem_iUnion.1 hm
    refine between_off_ends (hs t).2 (hs t).1
      (fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁) (fun e => ?_) (turn_goal J₁.e) ht
    by_cases he : e = J₀.e
    · simp only [if_pos he]
      have h1 := finish_cutTo e (isClosed_cutOf hF₀ t x.D₀) (meets_cutOf (hs t).1 (ok.flanks₀ t))
      exact ⟨h1.2, cut_off_ends E.ok₀ h1.1⟩
    · simp only [if_neg he]
      have h1 := finish_cutTo e (isClosed_cutOf hF₁ t x.D₁) (meets_cutOf (hs t).1 (ok.flanks₁ t))
      exact ⟨h1.2, cut_off_ends E.ok₁ h1.1⟩
  obtain ⟨MT, hMT⟩ := away_from_goal J₁.e Tc hgoalT
  set M := max (max (30 * J₀.L - x.D₀) (x.D₁ - 12 * J₁.L)) MT + 1 with hM
  have M1 : 30 * J₀.L - x.D₀ < M := by
    have : 30 * J₀.L - x.D₀ ≤ max (max (30 * J₀.L - x.D₀) (x.D₁ - 12 * J₁.L)) MT :=
      (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have M2 : x.D₁ - 12 * J₁.L < M := by
    have : x.D₁ - 12 * J₁.L ≤ max (max (30 * J₀.L - x.D₀) (x.D₁ - 12 * J₁.L)) MT :=
      (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have M3 : MT < M := by
    have : MT ≤ max (max (30 * J₀.L - x.D₀) (x.D₁ - 12 * J₁.L)) MT := le_max_right _ _
    linarith
  set Nb : Set Sph := lev (-J₁.e.sign) (-M) with hNb
  have Nbmem : ∀ q ∈ Nb, q ∈ half ∧ M < J₁.e.sign * level q := by
    rintro q ⟨hq, hlt⟩
    rw [neg_mul] at hlt
    exact ⟨hq, by linarith⟩
  have inNb : ∀ q : Sph, q ∈ half → q ∈ J₁.e.near M → q ∈ Nb := by
    intro q hq hn
    have := (mem_near_iff _ _ hq).1 hn
    refine ⟨hq, ?_⟩
    rw [neg_mul]
    linarith
  have goalnear : J₁.e.turn (pt 0) ∈ J₁.e.near M := by
    show low (-M) (J₁.e.turn (J₁.e.turn (pt 0)))
    rw [turn_turn_end]
    exact Or.inl rfl
  have hpolecl : pole ∈ closure half := N17_2Chart.pole_mem
  have tend : ∀ f : SphereMap, ContinuousOn f (closure half) → f pole = J₁.e.turn (pt 0) →
      ∀ᶠ w in 𝓝[half] pole, f w ∈ J₁.e.near M := by
    intro f hf e
    have h1 : Tendsto f (𝓝[half] pole) (𝓝 (f pole)) :=
      (hf pole hpolecl).mono_left (nhdsWithin_mono _ subset_closure)
    rw [e] at h1
    exact h1.eventually ((isOpen_endNear _ _).mem_nhds goalnear)
  -- the chart of the alternative chord
  have hU := trimU_subset J₀ J₁ κ x₀ (R z) z
  have hEx : Extended a.f half (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z) :=
    extended_dilation (Real.exp_pos _) hU hn.1 (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1)
  have haimg : a.f '' half = a.region := rfl
  have hagoal : a.f pole = J₁.e.turn (pt 0) :=
    (farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ)
      (x₀ := x₀) (R := R z) ok hn).2
  have hdimg : x.d.f '' half = x.d.region := ok.good.2.1.1.2.2.1.image_eq
  obtain ⟨w', hw'K, hw'N, hw'h⟩ : ∃ w', x.d.f w' ∈ KM ∧ x.d.f w' ∈ J₁.e.near M ∧ w' ∈ half := by
    have : (𝓝[half] pole).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpolecl
    exact (hfar.and ((tend _ ok.good.2.1.2 ok.goal).and self_mem_nhdsWithin)).exists
  set oM := x.d.f w' with hoM
  have oMN : oM ∈ Nb := inNb _ (hregh (KMsub hw'K).1) hw'N
  filter_upwards [tend _ hEx.2 hagoal, self_mem_nhdsWithin] with w hwn hwh
  set o := a.f w with ho
  have oreg : o ∈ a.region := haimg ▸ mem_image_of_mem _ hwh
  have oG : o ∈ half \ G := by
    have h1 := oreg
    rw [baseq] at h1
    exact connectedComponentIn_subset _ _ h1
  have oN : o ∈ Nb := inNb _ oG.1 hwn
  -- a point of the first part at the level of the first end
  obtain ⟨s, hsF, hsd⟩ : ∃ s ∈ firstPart J₀ J₁ κ phys x, J₀.e.sign * level s < x.D₀ - 22 * J₀.L := by
    by_cases hpd : J₀.e.sign * level p ≤ x.D₀ - 25 * J₀.L
    · exact ⟨p, hpF, by linarith⟩
    rw [not_le] at hpd
    set U : Set Sph := lev (-J₀.e.sign) (-(x.D₀ - 25 * J₀.L)) with hUd
    have memU : ∀ q, q ∈ U ↔ q ∈ half ∧ x.D₀ - 25 * J₀.L < J₀.e.sign * level q := fun q => by
      show q ∈ half ∧ _ ↔ _
      rw [neg_mul, neg_lt_neg_iff]
    have KMo : IsOpen KM := (hregopen.sdiff γc).connectedComponentIn
    have pU : p ∈ KM ∩ U := ⟨hpKM, (memU p).2 ⟨hregh hpre.1, hpd⟩⟩
    set Q := connectedComponentIn (KM ∩ U) p with hQ
    have Qo : IsOpen Q := (KMo.inter (lev_open _ _)).connectedComponentIn
    have Qsub : Q ⊆ KM ∩ U := connectedComponentIn_subset _ _
    have pQ : p ∈ Q := mem_connectedComponentIn pU
    have oMQ : oM ∉ Q := by
      intro h
      have h1 := ((memU _).1 (Qsub h).2).2
      have h2 := (Nbmem _ oMN).2
      rw [hδ] at h2
      linarith
    obtain ⟨s, hsK, hscl, hsQ⟩ : ∃ s ∈ KM, s ∈ closure Q ∧ s ∉ Q := by
      by_contra hcon
      push Not at hcon
      have hsub : KM ⊆ Q ∪ (closure Q)ᶜ := fun q hq => by
        by_cases h : q ∈ closure Q
        · exact Or.inl (hcon q hq h)
        · exact Or.inr h
      have := isPreconnected_connectedComponentIn.subset_left_of_subset_union Qo isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) hsub ⟨p, hpKM, pQ⟩
      exact oMQ (this hw'K)
    have sh : s ∈ half := hregh (KMsub hsK).1
    have slow : x.D₀ - 26 * J₀.L ≤ J₀.e.sign * level s := by
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨q, hqV, hqQ⟩ := mem_closure_iff.1 hscl _ (lev_open J₀.e.sign (x.D₀ - 26 * J₀.L)) ⟨sh, hcon⟩
      have h1 := ((memU _).1 (Qsub hqQ).2).2
      have h2 := hqV.2
      linarith
    have shigh : J₀.e.sign * level s ≤ x.D₀ - 25 * J₀.L := by
      by_contra hcon
      rw [not_le] at hcon
      have sU : s ∈ KM ∩ U := ⟨hsK, (memU s).2 ⟨sh, hcon⟩⟩
      obtain ⟨q, hqV, hqQ⟩ := mem_closure_iff.1 hscl _ (KMo.inter (lev_open _ _)).connectedComponentIn
        (mem_connectedComponentIn sU)
      have e1 := connectedComponentIn_eq hqV
      have e2 := connectedComponentIn_eq hqQ
      exact hsQ (by rw [hQ, e2, ← e1]; exact mem_connectedComponentIn sU)
    refine ⟨s, ?_, by linarith⟩
    have hpre' : IsPreconnected (insert s Q) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hscl subset_closure)
    refine hpre'.subset_connectedComponentIn (Or.inr pQ) (fun q hq => ?_) (mem_insert _ _)
    have hqK : q ∈ KM := by
      rcases hq with rfl | hq
      exacts [hsK, (Qsub hq).1]
    have hqd : x.D₀ - 26 * J₀.L ≤ J₀.e.sign * level q := by
      rcases hq with rfl | hq
      · exact slow
      · have := ((memU _).1 (Qsub hq).2).2
        linarith
    have qh : q ∈ half := hregh (KMsub hqK).1
    refine ⟨(KMsub hqK).1, ?_⟩
    rintro (h | h)
    · exact (KMsub hqK).2 h
    · refine notMem_hull E.ok₁ qh ?_ h
      rw [hδ, ← hscale]
      linarith
  have sFa : s ∈ a.region \ γ := by
    rw [← hsame] at hsF
    have h1 := connectedComponentIn_subset _ _ hsF
    exact ⟨h1.1, fun h => h1.2 (Or.inl h)⟩
  have hFa : firstPart J₀ J₁ κ phys x ⊆ a.region \ γ := by
    intro q hq
    rw [← hsame] at hq
    have h1 := connectedComponentIn_subset _ _ hq
    exact ⟨h1.1, fun h => h1.2 (Or.inl h)⟩
  have sKM : s ∈ KM := hFKM hsF
  have sh : s ∈ half := hregh (KMsub sKM).1
  -- the first application
  have hcompletion : ∀ q ∈ completionSet J₀ J₁ κ R x, q ∈ half → x.D₀ - 20 * J₀.L < J₀.e.sign * level q := by
    intro q hq hqh
    have h1 := hd.inWin ⟨hq, hqh⟩
    have h2 := (mem_near_iff _ _ hqh).1 h1
    change x.D₀ + (J₀.box κ).off - 20 * J₀.L < _ at h2
    linarith [off₀.1]
  have hMbsplit : Mb = completionSet J₀ J₁ κ R x ∪ D '' (x.cross J₀ κ).trace := image_union _ _ _
  have hC₀hull : C₀ ⊆ hull J₀ κ x.D₀ := iUnion_subset fun t => closing_first E h ok hs t
  set F₁ : Set Sph := H ∪ γ ∪ T with hF₁d
  set F₂ : Set Sph := H ∪ Mb ∪ C₀ with hF₂d
  have F₁c : IsClosed F₁ := (Hcl.union γc).union Tc.isClosed
  have F₂c : IsClosed F₂ := (Hcl.union Mbc.isClosed).union C₀c
  have hcH : halfᶜ ⊆ H := fun q hq => Or.inl (Or.inl hq)
  have hPH : x.P.trace ⊆ H := fun q hq => Or.inl (Or.inr hq)
  have hF12 : F₁ ∩ F₂ = H := by
    apply Subset.antisymm
    · rintro q ⟨h1, h2⟩
      by_cases hqh : q ∈ half
      swap
      · exact hcH hqh
      rcases h2 with (h2 | h2) | h2
      · exact h2
      · rw [hMbsplit] at h2
        rcases h2 with h2 | h2
        swap
        · exact hPH (crossP h2)
        rcases h1 with (h1 | h1) | h1
        · exact h1
        · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h1
          exact absurd h2 (Set.disjoint_left.1 (hd.free i) ⟨w, hw.1, e⟩)
        · exact absurd h1 (Set.disjoint_left.1 hd.offFlanks ⟨h2, hqh⟩)
      · rcases h1 with (h1 | h1) | h1
        · exact h1
        · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h1
          exact absurd (Or.inl (Or.inl (hC₀hull h2))) (Set.disjoint_left.1 (g.offHull i) ⟨w, hw.1, e⟩)
        · obtain ⟨t, ht⟩ := mem_iUnion.1 h1
          have hdeep := hull_deep E.ok₀ hqh (hC₀hull h2)
          exact Or.inr (mem_iUnion_of_mem t (αmem t q (htr t ht) hqh (by linarith)))
    · exact subset_inter (fun q hq => Or.inl (Or.inl hq)) (fun q hq => Or.inl (Or.inl hq))
  have NbF₁ : Nb ⊆ half \ F₁ := by
    intro q hq
    obtain ⟨qh, qd⟩ := Nbmem q hq
    have qd0 : J₀.e.sign * level q < -M := by
      have := hδ q
      linarith
    refine ⟨qh, ?_⟩
    rintro ((((h1 | h1) | h1) | h1) | h1)
    · exact h1 qh
    · have := hPdepth q h1 qh
      linarith
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h1
      have := αdeep t q ht qh
      linarith
    · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h1
      have hwin : q ∈ J₁.e.near (x.D₁ - 12 * J₁.L) := (mem_near_iff _ _ qh).2 (by linarith)
      exact Set.disjoint_left.1 (g.away i) ⟨w, hw.1, e⟩ hwin
    · exact hMT q ((mem_near_iff _ _ qh).2 (by linarith)) h1
  have KMF₁ : KM ⊆ half \ F₁ := by
    intro q hq
    have h1 := KMsub hq
    have h2 := hreg h1.1
    refine ⟨h2.1, ?_⟩
    rintro ((((h3 | h3) | h3) | h3) | h3)
    · exact h3 h2.1
    · exact h2.2 (Or.inr h3)
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h3
      exact h2.2 (Or.inl (mem_iUnion_of_mem t (αsub t ht)))
    · exact h1.2 h3
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h3
      exact h2.2 (Or.inl (mem_iUnion_of_mem t (htr t ht)))
  have a₁ : o ∈ connectedComponentIn (half \ F₁) s := by
    have hu : IsPreconnected (KM ∪ Nb) :=
      isPreconnected_connectedComponentIn.union oM hw'K oMN (lev_preconnected _ _)
    exact hu.subset_connectedComponentIn (Or.inl sKM) (union_subset KMF₁ NbF₁) (Or.inr oN)
  set Wl : Set Sph := lev J₀.e.sign (x.D₀ - 22 * J₀.L) with hWl
  have WF₂ : Wl ⊆ half \ F₂ := by
    rintro q ⟨qh, qd⟩
    refine ⟨qh, ?_⟩
    have hP : q ∈ x.P.trace → False := fun h => by
      have := hPdepth q h qh
      linarith
    rintro ((((h1 | h1) | h1) | h1) | h1)
    · exact h1 qh
    · exact hP h1
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h1
      have := αdeep t q ht qh
      linarith
    · rw [hMbsplit] at h1
      rcases h1 with h1 | h1
      · have := hcompletion q h1 qh
        linarith
      · exact hP (crossP h1)
    · have := hull_deep E.ok₀ qh (hC₀hull h1)
      linarith
  have a₂ : o ∈ connectedComponentIn (half \ F₂) s := by
    refine (lev_preconnected _ _).subset_connectedComponentIn (show s ∈ Wl from ⟨sh, hsd⟩) WF₂ ⟨oN.1, ?_⟩
    have h1 := (Nbmem o oN).2
    rw [hδ] at h1
    linarith
  have j₁ := half_janiszewski F₁c F₂c (fun q hq => Or.inl (Or.inl (hcH hq))) (fun q hq => Or.inl (Or.inl (hcH hq)))
    (hF12 ▸ Hpre) a₁ a₂
  -- the second application
  set K : Set Sph := halfᶜ ∪ Mb ∪ C₀ ∪ T with hKd
  have Kcl : IsClosed K := ((N15_3Acc.isClosed_compl_half.union Mbc.isClosed).union C₀c).union Tc.isClosed
  have Kpre : IsPreconnected K := by
    have h1 : IsPreconnected (halfᶜ ∪ Mb) := by
      obtain ⟨y, hy, hyc⟩ := hMbH.wall
      exact hcompl.union y hyc hy hMbH.connected.isPreconnected
    have e : K = ⋃ t, ((halfᶜ ∪ Mb) ∪ ((z.2.1 t).trace ∪ closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t (z.2.1 t))) := by
      have : Nonempty Side := ⟨.left⟩
      rw [← union_iUnion, iUnion_union_distrib, hKd, union_assoc (halfᶜ ∪ Mb), union_comm C₀ T]
    rw [e]
    have z0 : pole ∈ halfᶜ := fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
    refine isPreconnected_iUnion ⟨pole, mem_iInter.2 fun _ => Or.inl (Or.inl z0)⟩ fun t => ?_
    have cl : Clump ((z.2.1 t).trace ∪ closing J₀ κ (x₀.c t) x₀.D₀ x.D₀ t (z.2.1 t)) :=
      clump_union_closing hF₀ (hd.fit.gates₀ t) (clump_trace _) Subset.rfl
    obtain ⟨y, hy, hyc⟩ := flank_closing_wall (x₀ := x₀) E ok hs t
    exact h1.union y (Or.inl hyc) hy cl.connected.isPreconnected
  have KG : K ⊆ G := by
    rw [hGe]
    rintro q (((h1 | h1) | h1) | h1)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (hC₀C h1)
    · exact Or.inl (Or.inl (Or.inr h1))
  have γC : ∀ q ∈ γ, q ∈ C → False := by
    intro q hq hqC
    obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hq
    refine Set.disjoint_left.1 (g.offHull i) ⟨w, hw.1, e⟩ ?_
    rcases closings_subset_hulls E h ok hs hqC with h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inr h1
  have hF34 : (γ ∪ K) ∩ G = K := by
    apply Subset.antisymm
    · rintro q ⟨h1 | h1, h2⟩
      swap
      · exact h1
      rw [hGe] at h2
      rcases h2 with ((h2 | h2) | h2) | h2
      · exact Or.inl (Or.inl (Or.inl h2))
      · exact Or.inr h2
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact (γC q h1 h2).elim
    · exact fun q hq => ⟨Or.inr hq, KG hq⟩
  have Gc : IsClosed G := by
    rw [hGe]
    exact ((N15_3Acc.isClosed_compl_half.union Tc.isClosed).union Mbc.isClosed).union Cc
  have a₃ : o ∈ connectedComponentIn (half \ (γ ∪ K)) s := by
    refine connectedComponentIn_mono s (sdiff_subset_sdiff_right ?_) j₁
    rintro q (h1 | ((h1 | h1) | h1) | h1)
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inl (Or.inl (hcH h1)))
    · exact Or.inr (Or.inl (Or.inr h1))
    · exact Or.inr (Or.inr h1)
    · exact Or.inl (Or.inr h1)
  have a₄ : o ∈ connectedComponentIn (half \ G) s := by
    have h1 : s ∈ connectedComponentIn (half \ G) p := baseq ▸ sFa.1
    rw [← connectedComponentIn_eq h1, ← baseq]
    exact oreg
  have j₂ := half_janiszewski (γc.union Kcl) Gc (fun q hq => Or.inr (Or.inl (Or.inl (Or.inl hq))))
    (fun q hq => by rw [hGe]; exact Or.inl (Or.inl (Or.inl hq))) (hF34.symm ▸ Kpre) a₃ a₄
  set Z := connectedComponentIn (half \ ((γ ∪ K) ∪ G)) s with hZ
  have Zsub : Z ⊆ half \ ((γ ∪ K) ∪ G) := connectedComponentIn_subset _ _
  have sZ : s ∈ Z := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, j₂⟩)
  have Za : Z ⊆ a.region \ γ := by
    have h1 : s ∈ connectedComponentIn (half \ G) p := baseq ▸ sFa.1
    have h2 : Z ⊆ connectedComponentIn (half \ G) s :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn sZ
        fun q hq => ⟨(Zsub hq).1, fun h => (Zsub hq).2 (Or.inr h)⟩
    rw [← connectedComponentIn_eq h1, ← baseq] at h2
    exact fun q hq => ⟨h2 hq, fun h => (Zsub hq).2 (Or.inl (Or.inl h))⟩
  have hu : IsPreconnected (firstPart J₀ J₁ κ phys x ∪ Z) :=
    isPreconnected_connectedComponentIn.union s hsF sZ isPreconnected_connectedComponentIn
  exact hu.subset_connectedComponentIn (Or.inl hpF) (union_subset hFa Za) (Or.inr j₂)

/-- **The far end of the alternative chord is seen from the base point.** -/
theorem trimAltFarStep (κ : Shape) : TrimAltFarStep κ := by
  intro J₀ J₁ E hκ₀ _ r₀ r₁ _ _ ρ _ N₀ B₀ hroom N phys W x₀ R Φ h x ok hs
  exact far_mem E hκ₀ hroom h ok hs N

end IGBlueprint.Lib.N11_4
