import IGBlueprint.Lib.N53_2FinInv
import IGBlueprint.Lib.N29_5FinCell
import InteractingSLE.Spec.Sec6.Aux31Outer

/-!
# Node 53.2: accesses

`Acc U F q`: the filter `F` has connected sets of `Om U` which tend to the boundary point `q` of the packed plane. The inverse of the outer chart
has a real limit along an access (`Acc.lim`). `close`: two accesses which are joined by a small connected set have close limits.
`side_loc`: each side of a proper line is locally connected at the line.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N45_1Fin (Chart lift zero_D open_D mem_cl_D cis_eq lift_deck)
open IGBlueprint.Lib.N29_5Fin (Diam pk pk_mem continuous_pk)
open IGBlueprint.Lib.N29_1 (ProperLine arcOf chart isArcFrom_arcOf mem_arc_arcOf chart_mem_arc cc_eq_of_split zero_mem_arc)

/-- An access to a boundary point. -/
structure Acc (U : Window) (F : Filter ℂ) (q : ℂ) : Prop where
  ne : F.NeBot
  tend : Tendsto pk F (𝓝 q)
  conn : ∀ A ∈ F, ∃ S ∈ F, S ⊆ A ∧ IsPreconnected S
  dom : Om U ∈ F

open scoped Classical in
/-- The boundary value of the lifted chart, in the packed plane. -/
def imp (f : SphereMap) (s x : ℝ) : Sph := if f (cpt x) = pole then pt 1 else pt (pk (lift f s (x : ℂ)))

variable {U : Window} {s : ℝ} {f : SphereMap} {F G : Filter ℂ} {q : ℂ}

theorem cis_cl (x : ℝ) : cis x ∈ closure D := by rw [mem_cl_D, (cis_eq x).symm, Complex.norm_exp]; simp

theorem pole_only (hq : q ∈ Pk) (h : expPacked (pt q) = pole) : q = 1 := by
  rcases hq with hq | hq | hq
  · rw [N42_4Fin.expPacked_diam hq] at h; exact absurd h (OnePoint.coe_ne_infty _)
  · exact hq
  · rw [hq, N42_4Fin.expPacked_neg] at h; exact absurd h (OnePoint.coe_ne_infty _)

/-- **The limit along an access.** -/
theorem Acc.lim (h : Chart U s f) (hq : q ∈ Pk) (hb : expPacked (pt q) ∉ onSphere U) (a : Acc U F q) :
    ∃ x : ℝ, Tendsto (psi f s) F (𝓝 (x : ℂ)) ∧ f (cpt x) = expPacked (pt q) ∧ imp f s x = pt q := by
  have := a.ne
  have hc : Cauchy (map (psi f s) F) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, h1⟩ := small h hq hb hε
    obtain ⟨S, hS, hSA, hSc⟩ := a.conn _ (inter_mem (a.tend (ball_mem_nhds q hδ)) a.dom)
    refine ⟨psi f s '' S, image_mem_map hS, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩ _ ⟨W, hW, rfl⟩
    rw [dist_eq_norm]
    exact h1 S hSc (fun V hV => (hSA hV).2) (fun V hV => (hSA hV).1) Z hZ W hW
  obtain ⟨x, hx⟩ := cauchy_iff_exists_le_nhds.1 hc
  have hx : Tendsto (psi f s) F (𝓝 x) := hx
  have him : x.im = 0 := by
    have h1 : Tendsto (fun Z => (psi f s Z).im) F (𝓝 x.im) := (Complex.continuous_im.tendsto x).comp hx
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (ge_of_tendsto h1 (Filter.mem_of_superset a.dom fun Z hZ => le_of_lt (show 0 < (psi f s Z).im from psi_mem h hZ)))
    obtain ⟨δ, hδ, h2⟩ := im_small h hq hb hη
    rw [zero_add]
    exact le_of_tendsto h1 (Filter.mem_of_superset (inter_mem (a.tend (ball_mem_nhds q hδ)) a.dom) fun Z hZ => (h2 Z hZ.2 hZ.1).le)
  have hxr : x = ((x.re : ℝ) : ℂ) := Complex.ext rfl him
  rw [hxr] at hx
  have hpk : Tendsto pk F (𝓝[Pk] q) := tendsto_nhdsWithin_iff.2 ⟨a.tend, Eventually.of_forall pk_Pk⟩
  have hu : Tendsto (fun Z => Complex.exp (Complex.I * psi f s Z)) F (𝓝[closure D] (cis x.re)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.mem_of_superset a.dom fun Z hZ => subset_closure (exp_D (psi_mem h hZ))⟩
    rw [← cis_eq]
    exact ((by fun_prop : Continuous fun z : ℂ => Complex.exp (Complex.I * z)).tendsto _).comp hx
  have hval : f (cpt x.re) = expPacked (pt q) := by
    have h1 := (h.cont_pt (cis x.re) (cis_cl _)).tendsto.comp hu
    refine tendsto_nhds_unique h1 (((N42_4Fin.expPacked_cont q hq).tendsto.comp hpk).congr' ?_)
    filter_upwards [a.dom] with Z hZ
    show expPacked (pt (pk Z)) = f (pt _)
    rw [exp_psi h hZ, N34_5FinPrj.expPacked_pk]
  refine ⟨x.re, hx, hval, ?_⟩
  unfold imp
  split_ifs with hp
  · rw [pole_only hq (hval.symm.trans hp)]
  · congr 1
    have h1 : Tendsto (lift f s) (map (psi f s) F) (𝓝 (lift f s (x.re : ℂ))) := by
      have h2 := h.lift_cont (x.re : ℂ) ⟨by simp, by rw [cis_eq]; exact hp⟩
      refine h2.tendsto.mono_left (tendsto_nhdsWithin_iff.2 ⟨hx, ?_⟩)
      filter_upwards [a.dom] with Z hZ
      have h3 := psi_mem h hZ
      exact ⟨le_of_lt h3, h.fin_D (exp_D h3)⟩
    have h2 : Tendsto (fun Z => pk (lift f s (psi f s Z))) F (𝓝 (pk (lift f s (x.re : ℂ)))) := (continuous_pk.tendsto _).comp h1
    refine tendsto_nhds_unique h2 (a.tend.congr' ?_)
    filter_upwards [a.dom] with Z hZ
    rw [lift_psi h hZ]

/-- **Two accesses which are joined by a small connected set.** -/
theorem close (h : Chart U s f) (hq : q ∈ Pk) (hb : expPacked (pt q) ∉ onSphere U) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : Set ℂ) (F G : Filter ℂ) (x y : ℂ), IsPreconnected S → S ⊆ Om U → (∀ Z ∈ S, pk Z ∈ ball q δ) →
      Tendsto (psi f s) F (𝓝 x) → Tendsto (psi f s) G (𝓝 y) → (∃ᶠ Z in F, Z ∈ S) → (∃ᶠ Z in G, Z ∈ S) → ‖x - y‖ < ε := by
  obtain ⟨δ, hδ, h1⟩ := small h hq hb (show 0 < ε / 3 by linarith)
  refine ⟨δ, hδ, fun S F G x y hS hSO hSq hx hy hF hG => ?_⟩
  obtain ⟨Z, hZ, hZ'⟩ := (hF.and_eventually (hx (ball_mem_nhds x (show 0 < ε / 3 by linarith)))).exists
  obtain ⟨W, hW, hW'⟩ := (hG.and_eventually (hy (ball_mem_nhds y (show 0 < ε / 3 by linarith)))).exists
  have h2 := h1 S hS hSO hSq Z hZ W hW
  have h3 : ‖psi f s Z - x‖ < ε / 3 := by rw [← dist_eq_norm]; exact hZ'
  have h4 : ‖psi f s W - y‖ < ε / 3 := by rw [← dist_eq_norm]; exact hW'
  calc ‖x - y‖ = ‖-(psi f s Z - x) + (psi f s Z - psi f s W) + (psi f s W - y)‖ := by congr 1; ring
    _ ≤ ‖psi f s Z - x‖ + ‖psi f s Z - psi f s W‖ + ‖psi f s W - y‖ := (norm_add₃_le).trans (by rw [norm_neg])
    _ < ε := by linarith

/-! ### The sides of a line -/

/-- **Each side of a proper line is locally connected at the line.** -/
theorem side_loc {f : ℝ → ℂ} (hf : ProperLine f) {O O' : Set ℂ} (hO : IsOpen O) (hO' : IsOpen O') (hd : Disjoint O O')
    (hc : O ∪ O' = (range f)ᶜ) (hOc : IsPreconnected O) (hn : O'.Nonempty) {t : ℝ} (ht : f t ∈ closure O) {A : Set ℂ}
    (hA : A ∈ 𝓝[O] (f t)) : ∃ S ∈ 𝓝[O] (f t), S ⊆ A ∩ O ∧ IsPreconnected S := by
  obtain ⟨w, hw⟩ := hn
  have hfw : ∀ t, f t ≠ w := fun t e => (hc.subset (.inr hw)) ⟨t, e⟩
  have hw' : w ∉ O := fun h => disjoint_left.1 hd h hw
  set J : Set ℂ := InteractingSLE.Foundations.ThetaCurve.arc (arcOf w fun t => f (-t)) ∪ InteractingSLE.Foundations.ThetaCurve.arc (arcOf w f) with hJd
  have hJm : ∀ ζ, ζ ∈ J ↔ ζ = 0 ∨ ∃ t, ζ = chart w (f t) := fun ζ => by
    constructor
    · rintro (h | h)
      · exact (mem_arc_arcOf h).imp id fun ⟨t, _, h⟩ => ⟨-t, h⟩
      · exact (mem_arc_arcOf h).imp id fun ⟨t, _, h⟩ => ⟨t, h⟩
    · rintro (rfl | ⟨t, rfl⟩)
      · exact .inl zero_mem_arc
      · rcases le_total 0 t with h | h
        · exact .inr (chart_mem_arc h)
        · have := chart_mem_arc (w₀ := w) (g := fun t => f (-t)) (neg_nonneg.2 h)
          rw [neg_neg] at this; exact .inl this
  have hJ : LQGMetric.JordanMap.IsJordanCurve J := by
    have h1 := isArcFrom_arcOf (w₀ := w) (hf.cont.comp continuous_neg) (hf.tendsto_norm_atBot.comp tendsto_neg_atTop_atBot)
      (fun a _ b _ h => neg_injective (hf.inj h)) fun t _ => hfw (-t)
    have h2 := isArcFrom_arcOf (w₀ := w) hf.cont hf.tendsto_norm_atTop (hf.inj.injOn) fun t _ => hfw t
    simp only [Function.comp, neg_zero] at h1
    refine InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union h1 h2 ?_
    rintro ζ ⟨h3, h4⟩
    rcases mem_arc_arcOf h3 with rfl | ⟨a, ha, e⟩
    · exact .inl rfl
    rcases mem_arc_arcOf h4 with rfl | ⟨b, hb, e'⟩
    · exact .inl rfl
    have h5 : -a = b := hf.inj (N29_1.chart_inj.1 (e.symm.trans e'))
    have h6 : b = 0 := by linarith
    right; rw [e', h6]; rfl
  -- the two sides in the chart
  have hco : ∀ {V : Set ℂ}, IsOpen V → IsOpen {ζ : ℂ | ζ ≠ 0 ∧ ζ⁻¹ + w ∈ V} := fun {V} hV => by
    have h1 : ContinuousOn (fun ζ : ℂ => ζ⁻¹ + w) {0}ᶜ := (continuousOn_inv₀).add continuousOn_const
    exact h1.isOpen_inter_preimage isOpen_compl_singleton hV
  have hmem : ∀ {V : Set ℂ}, w ∉ V → chart w '' V = {ζ : ℂ | ζ ≠ 0 ∧ ζ⁻¹ + w ∈ V} := fun {V} hV => by
    ext ζ
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨fun h => hV (N29_1.chart_eq_zero_iff.1 h ▸ hz), ?_⟩
      show (z - w)⁻¹⁻¹ + w ∈ V
      rw [inv_inv, sub_add_cancel]; exact hz
    · rintro ⟨-, h⟩; exact ⟨_, h, N29_1.chart_inv⟩
  have hcc : ContinuousOn (chart w) O := fun z hz => (N29_1.continuousAt_chart (show z ≠ w by rintro rfl; exact hw' hz)).continuousWithinAt
  obtain ⟨z₀, hz₀⟩ : O.Nonempty := closure_nonempty_iff.1 ⟨_, ht⟩
  have hDc : connectedComponentIn Jᶜ (chart w z₀) = chart w '' O := by
    refine cc_eq_of_split (Dn := {ζ : ℂ | ζ ≠ 0 ∧ ζ⁻¹ + w ∈ O'}) (by rw [hmem hw']; exact hco hO) (hco hO') ?_ ?_ (hOc.image _ hcc)
      (mem_image_of_mem _ hz₀)
    · rw [hmem hw']
      exact disjoint_left.2 fun ζ h1 h2 => disjoint_left.1 hd h1.2 h2.2
    · rw [hmem hw']
      ext ζ
      rw [mem_compl_iff, hJm]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rintro (h | ⟨t, rfl⟩)
          · exact h1 h
          · refine hc.subset (.inl h2) ⟨t, ?_⟩
            show f t = (f t - w)⁻¹⁻¹ + w
            rw [inv_inv, sub_add_cancel]
        · rintro (h | ⟨t, rfl⟩)
          · exact h1 h
          · refine hc.subset (.inr h2) ⟨t, ?_⟩
            show f t = (f t - w)⁻¹⁻¹ + w
            rw [inv_inv, sub_add_cancel]
      · intro h
        push Not at h
        have h1 : ζ⁻¹ + w ∈ O ∪ O' := by
          rw [hc]; rintro ⟨t, e⟩
          exact h.2 t (by rw [e, N29_1.chart_inv])
        exact h1.imp (fun h2 => ⟨h.1, h2⟩) fun h2 => ⟨h.1, h2⟩
  have hbd : Bornology.IsBounded (connectedComponentIn Jᶜ (chart w z₀)) := by
    rw [hDc]
    obtain ⟨ρ, hρ, h1⟩ := Metric.isOpen_iff.1 hO' w hw
    refine (isBounded_iff_forall_norm_le).2 ⟨ρ⁻¹, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    show ‖(z - w)⁻¹‖ ≤ _
    rw [norm_inv]
    refine inv_anti₀ hρ (not_lt.1 fun h2 => disjoint_left.1 hd hz (h1 ?_))
    rwa [mem_ball, dist_eq_norm]
  have hz₀J : chart w z₀ ∈ Jᶜ := by
    rw [mem_compl_iff, hJm]
    rintro (h | ⟨t, h⟩)
    · exact hw' (N29_1.chart_eq_zero_iff.1 h ▸ hz₀)
    · exact hc.subset (.inl hz₀) ⟨t, (N29_1.chart_inj.1 h).symm⟩
  have hct := N29_1.continuousAt_chart (hfw t)
  have hcl : chart w (f t) ∈ closure (connectedComponentIn Jᶜ (chart w z₀)) := by
    rw [hDc]; exact hct.continuousWithinAt.mem_closure_image ht
  have hloc := InteractingSLE.Sec6.isLocConnWithin_of_jordan hJ hz₀J hbd hcl
  rw [hDc] at hloc
  -- back to the plane
  have hne : chart w (f t) ≠ 0 := fun e => hfw t (N29_1.chart_eq_zero_iff.1 e)
  have hback : ContinuousAt (fun ζ : ℂ => ζ⁻¹ + w) (chart w (f t)) := (continuousAt_inv₀ hne).add continuousAt_const
  have hv : (chart w (f t))⁻¹ + w = f t := by show (f t - w)⁻¹⁻¹ + w = _; rw [inv_inv, sub_add_cancel]
  obtain ⟨V, hV, hVA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hA
  have h1 : (fun ζ : ℂ => ζ⁻¹ + w) ⁻¹' V ∈ 𝓝 (chart w (f t)) := hback (by show V ∈ 𝓝 ((chart w (f t))⁻¹ + w); rw [hv]; exact hV)
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨S, hS, hSc, hSn⟩ := hloc ε hε
  have hS0 : S ⊆ {0}ᶜ := fun ζ hζ => by
    have := (hS hζ).1
    rw [hmem hw'] at this; exact this.1
  refine ⟨(fun ζ : ℂ => ζ⁻¹ + w) '' S, ?_, ?_, hSc.image _ ((continuousOn_inv₀.mono hS0).add continuousOn_const)⟩
  · have h3 : Tendsto (chart w) (𝓝[O] (f t)) (𝓝[chart w '' O] (chart w (f t))) :=
      tendsto_nhdsWithin_iff.2 ⟨hct.tendsto.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => mem_image_of_mem _ hz⟩
    filter_upwards [h3 hSn] with z hz
    exact ⟨_, hz, by show (z - w)⁻¹⁻¹ + w = z; rw [inv_inv, sub_add_cancel]⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    have h3 := (hS hζ).1
    rw [hmem hw'] at h3
    exact ⟨hVA ⟨h2 (hS hζ).2, h3.2⟩, h3.2⟩

end IGBlueprint.Lib.N53_2Fin
