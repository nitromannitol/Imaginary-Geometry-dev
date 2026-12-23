import IGBlueprint.Lib.N67_1FinExc

/-!
# Node 67.1: the coordinate change between two slit charts in exchanged planes

`up_conn`: the upper half of a connected symmetric open set is connected. `exists_link`: `fA`, `fB` are charts of slit domains with the common free real point `q`
(`-1/q` in the plane of `fB`). Then a set `U` on which `-1/fA` runs over the domain of `fB` has a coordinate change `P` with `fB ∘ P = -1/fA`.
This is the general form of `exists_cross`; the set `U` need not contain the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open QuantumZipper (Hbar)

theorem fold_half {U : Set ℂ} (hs : ∀ z ∈ U, conj z ∈ U) : U ∩ Hbar = fold '' U := by
  ext z; constructor
  · exact fun h => ⟨z, h.1, fold_of h.2⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, fold_mem w⟩
    rcases le_total 0 w.im with h | h
    · rwa [fold_of h]
    · rw [fold_neg h]; exact hs w hw

/-- **The upper half of a connected symmetric open set.** -/
theorem up_conn {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (hs : ∀ z ∈ U, conj z ∈ U) : IsPreconnected (U ∩ H) := by
  have hb : IsPreconnected (U ∩ Hbar) := by rw [fold_half hs]; exact hc.image _ continuous_fold.continuousOn
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hd
  by_contra hn
  rw [not_or, not_subset, not_subset] at hn
  obtain ⟨⟨x, hx, hxu⟩, ⟨x', hx', hxv⟩⟩ := hn
  have hxv' : x ∈ v := (huv hx).resolve_left hxu
  have hxu' : x' ∈ u := (huv hx').resolve_right hxv
  set O : Set ℂ := {z | ∀ᶠ w in 𝓝 z, w.im ≠ 0 → fold w ∈ u} with hO
  have hOo : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hcl : closure O ∩ (U ∩ Hbar) ⊆ O := by
    rintro z ⟨h1, h2, h3⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU z h2
    have hf : ∀ w ∈ ball z ε, fold w ∈ ball z ε := fun w hw => by
      have := fold_dist w z
      rw [fold_of h3] at this; exact this.trans_lt hw
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h1 _ isOpen_ball (mem_ball_self hε)
    obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, w ∈ ball z ε ∧ w.im ≠ 0 ∧ fold w ∈ u := by
      have h4 : Dense {w : ℂ | w.im ≠ 0} := by
        have h5 : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
        exact h5.preimage Complex.isOpenMap_im
      obtain ⟨w, hw, h6⟩ := mem_closure_iff_nhds.1 (h4 y) _ (inter_mem hy2 (isOpen_ball.mem_nhds hy1))
      exact ⟨w, hw.2, h6, hw.1 h6⟩
    have h4 : IsPreconnected (ball z ε ∩ H) := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have h5 : ball z ε ∩ H ⊆ U ∩ H := fun w hw => ⟨hb hw.1, hw.2⟩
    have h6 : ball z ε ∩ H ⊆ u := by
      refine (isPreconnected_iff_subset_of_disjoint.1 h4 u v hu hv (h5.trans huv) ?_).resolve_right fun h7 => ?_
      · exact eq_empty_of_subset_empty ((inter_subset_inter_left _ h5).trans hd.subset)
      · have h8 : fold w ∈ ball z ε ∩ H := ⟨hf w hw1, fold_up hw2⟩
        exact notMem_empty (fold w) (hd ▸ ⟨h5 h8, hw3, h7 h8⟩)
    filter_upwards [ball_mem_nhds z hε] with y hy hy'
    exact h6 ⟨hf y hy, fold_up hy'⟩
  have hin : ∀ y ∈ u, y ∈ H → y ∈ O := fun y hy hy' => by
    filter_upwards [(hu.inter isOpen_uh).mem_nhds ⟨hy, hy'⟩] with w hw _
    rw [fold_of (H_sub hw.2)]; exact hw.1
  have hne : ((U ∩ Hbar) ∩ O).Nonempty := ⟨x', ⟨hx'.1, H_sub hx'.2⟩, hin x' hxu' hx'.2⟩
  have h1 := hb.subset_of_closure_inter_subset hOo hne hcl ⟨hx.1, H_sub hx.2⟩
  have h2 : ∀ᶠ w in 𝓝 x, w.im ≠ 0 → fold w ∈ u := h1
  have h3 := h2.self_of_nhds (show (0 : ℝ) < x.im from hx.2).ne'
  rw [fold_of (H_sub hx.2)] at h3
  exact hxu h3

/-- `P` is a coordinate change on `U` with `fB ∘ P = -1/fA`. -/
structure Link (fA fB : ℂ → ℂ) (U : Set ℂ) (P : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ P U
  inj : InjOn P U
  symm : ∀ z ∈ U, P (conj z) = conj (P z)
  up : ∀ z ∈ U, z ∈ H → P z ∈ H
  real : ∀ x : ℝ, (x : ℂ) ∈ U → (P x).im = 0 ∧ 0 < deriv P x
  eq : ∀ z ∈ U, z ∈ Hbar → fA z ≠ 0 ∧ fB (P z) = -(fA z)⁻¹

variable {r r' q pA pB : ℝ} {T T' : Set ℂ} {a b : ℂ} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} {U : Set ℂ}

theorem free_side (h : Slit r T a fA θA) (hp : fA pA = q) (hq : (q : ℂ) ∉ T) : pA ≠ 0 ∧ 0 < pA * (q - r) := by
  obtain ⟨h0, -, h1⟩ := h.free_real (x := pA) (by rwa [hp])
  refine ⟨h0, ?_⟩
  rw [hp, Complex.ofReal_re] at h1
  rcases h0.lt_or_gt with h2 | h2
  · have h3 := h1 .left (show (0 : ℝ) < -1 * pA by linarith)
    have h4 : (0 : ℝ) < -1 * (q - r) := h3
    nlinarith
  · have h3 := h1 .right (show (0 : ℝ) < 1 * pA by linarith)
    have h4 : (0 : ℝ) < 1 * (q - r) := h3
    nlinarith

theorem exists_link (sA : Slit r T a fA θA) (sB : Slit r' T' b fB θB) (hq0 : q ≠ 0) (hpA : fA pA = q) (hqA : (q : ℂ) ∉ T)
    (hpB : fB pB = ((-q⁻¹ : ℝ) : ℂ)) (hqB : ((-q⁻¹ : ℝ) : ℂ) ∉ T') (hUo : IsOpen U) (hUs : ∀ z ∈ U, conj z ∈ U)
    (h0 : ∀ z ∈ U, z ∈ Hbar → fA z ≠ 0 ∧ fA z ≠ q) (hup : ∀ z ∈ U, z ∈ H → -(fA z)⁻¹ ∈ fB '' H)
    (hre : ∀ x : ℝ, (x : ℂ) ∈ U → -(fA x)⁻¹ ∉ fB '' H) : ∃ P, Link fA fB U P := by
  obtain ⟨hpA0, hrA⟩ := free_side sA hpA hqA
  obtain ⟨hpB0, hrB⟩ := free_side sB hpB hqB
  have hd1 : (0 : ℝ) < 1 := one_pos
  have hd2 : 0 < (q⁻¹) ^ 2 := by positivity
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0
  have uA := Slit.mob sA (c := 0) hpA hqA hpA0 hd1 hrA (newSet_closed sA.closed) (newSet_iff hd1.ne')
  have uB := Slit.mob sB (c := q⁻¹) hpB hqB hpB0 hd2 hrB (newSet_closed sB.closed) (newSet_iff hd2.ne')
  set gA := mf 0 1 q pA fA with hgA
  set gB := mf q⁻¹ ((q⁻¹) ^ 2) (-q⁻¹) pB fB with hgB
  have hjj : ∀ ζ : ℂ, ζ ≠ 0 → ζ ≠ q → jp q⁻¹ ((q⁻¹) ^ 2) (-q⁻¹) (-ζ⁻¹) = jp 0 1 q ζ := fun ζ h1 h2 => by
    have h3 := sub_ne_zero.2 h2
    have h4 : -ζ⁻¹ - ((-q⁻¹ : ℝ) : ℂ) = (ζ - q) / (q * ζ) := by push_cast; field_simp; ring
    unfold jp
    rw [h4]; push_cast; field_simp; ring
  have hq' : ∀ ζ : ℂ, ζ ≠ q → -ζ⁻¹ ≠ ((-q⁻¹ : ℝ) : ℂ) := fun ζ h h1 => h (by
    push_cast at h1; exact inv_injective (neg_injective h1))
  -- the points of `U`
  have hUA' : ∀ z ∈ U, z ≠ ((-(-pA) : ℝ) : ℂ) := fun z hz h => by
    rw [neg_neg] at h
    exact (h0 z hz (h ▸ real_mem pA)).2 (h ▸ hpA)
  have hback : ∀ z ∈ U, np (-pA) z ≠ ((-pA : ℝ) : ℂ) ∧ np pA (np (-pA) z) = z := fun z hz =>
    ⟨np_ne (neg_ne_zero.2 hpA0) (hUA' z hz), by have := np_np (neg_ne_zero.2 hpA0) (hUA' z hz); rwa [neg_neg] at this⟩
  set V : Set ℂ := {n | n ≠ ((-pA : ℝ) : ℂ) ∧ np pA n ∈ U} with hV
  have hUV : ∀ z ∈ U, np (-pA) z ∈ V := fun z hz => ⟨(hback z hz).1, by rw [(hback z hz).2]; exact hz⟩
  have hgAe : ∀ n ∈ V, gA n = jp 0 1 q (fA (np pA n)) := fun n hn => mf_of hn.1
  have hgBH : ∀ w ∈ H, np (-pB) w ∈ H ∧ gB (np (-pB) w) = jp q⁻¹ ((q⁻¹) ^ 2) (-q⁻¹) (fB w) := fun w hw => by
    have h1 : w ≠ ((-(-pB) : ℝ) : ℂ) := ne_real hw _
    refine ⟨np_up (neg_ne_zero.2 hpB0) hw, ?_⟩
    have h2 := np_np (neg_ne_zero.2 hpB0) h1
    rw [neg_neg] at h2
    rw [hgB, mf_of (np_ne (neg_ne_zero.2 hpB0) h1), h2]
  have hgBH' : ∀ m ∈ H, np pB m ∈ H ∧ gB m = jp q⁻¹ ((q⁻¹) ^ 2) (-q⁻¹) (fB (np pB m)) := fun m hm =>
    ⟨np_up hpB0 hm, mf_of (ne_real hm _)⟩
  have hO : Over gA gB V := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isOpen_iff_mem_nhds]
      rintro n ⟨h1, h2⟩
      filter_upwards [isOpen_ne.mem_nhds h1, (np_cont h1).eventually (hUo.mem_nhds h2)] with w hw hw' using ⟨hw, hw'⟩
    · rintro n ⟨h1, h2⟩
      refine ⟨fun h => h1 ?_, by rw [np_conj]; exact hUs _ h2⟩
      have := congrArg conj h; rwa [Complex.conj_conj, Complex.conj_ofReal] at this
    · intro n hn h
      have h3 := np_up hpA0 h
      obtain ⟨w, hw, h4⟩ := hup _ hn.2 h3
      obtain ⟨h5, h6⟩ := h0 _ hn.2 (H_sub h3)
      refine ⟨_, (hgBH w hw).1, ?_⟩
      rw [(hgBH w hw).2, h4, hjj _ h5 h6, hgAe n hn]
    · rintro x hx ⟨m, hm, h1⟩
      obtain ⟨h2, h3⟩ := hgBH' m hm
      have h4 : np pA x = ((pA * x / (x + pA) : ℝ) : ℂ) := np_real ..
      have h7 := hx.2
      rw [h4] at h7
      obtain ⟨h5, h6⟩ := h0 _ h7 (real_mem _)
      refine hre _ h7 ⟨_, h2, ?_⟩
      rw [hgAe _ hx, h3, h4, ← hjj _ h5 h6] at h1
      refine jp_inj hd2.ne' (fun h8 => ?_) (hq' _ h6) h1
      have h9 := sB.plate.up h2
      rw [h8] at h9; exact lt_irrefl _ (show (0 : ℝ) < ((-q⁻¹ : ℝ) : ℂ).im from h9)
  set tr := trans gA gB with htr
  have hbar : ∀ n ∈ V, n ∈ Hbar → tr n ∈ Hbar := fun n hn h => by
    by_contra h1
    have h2 := (im_sign uA.plate uB.plate hO hn).2.2 (not_le.1 h1)
    exact absurd h (not_le.2 h2)
  have htB : ∀ n ∈ V, tr n ≠ ((-pB : ℝ) : ℂ) := by
    intro n hn h
    have h1 : n.im = 0 := by
      obtain ⟨i1, i2⟩ := im_sign uA.plate uB.plate hO hn
      have h2 : (trans gA gB n).im = 0 := by rw [show trans gA gB n = _ from h, Complex.ofReal_im]
      rcases lt_trichotomy n.im 0 with h3 | h3 | h3
      · have := i2.1 h3; linarith
      · exact h3
      · have := i1.1 h3; linarith
    have hnb : n ∈ Hbar := show (0 : ℝ) ≤ n.im from h1.ge
    have h2 := trans_eq uA.plate uB.plate hO hn hnb
    have h3 : gB ((-pB : ℝ) : ℂ) = ((q⁻¹ : ℝ) : ℂ) := mf_pole
    rw [show trans gA gB n = _ from h, h3, hgAe n hn] at h2
    obtain ⟨h5, h6⟩ := h0 _ hn.2 (np_hbar hpA0 hnb)
    have h7 : jp 0 1 q ((0 : ℝ) : ℂ) = ((q⁻¹ : ℝ) : ℂ) := by rw [jp_real]; congr 1; field_simp; ring
    have h8 := jp_inj (c := 0) (d := 1) (q := q) one_ne_zero h6 (fun h => hq0 (Complex.ofReal_injective h).symm) (h2.symm.trans h7.symm)
    exact h5 (by rw [h8, Complex.ofReal_zero])
  have hdiff := trans_diff uA.plate uB.plate hO
  have hdA : ∀ z ∈ U, HasDerivAt (np (-pA)) ((((-pA) ^ 2 : ℝ) : ℂ) / (z + ((-pA : ℝ) : ℂ)) ^ 2) z := fun z hz => np_deriv (hUA' z hz)
  have hD : ∀ z ∈ U, HasDerivAt (fun z => np pB (tr (np (-pA) z))) (((pB ^ 2 : ℝ) : ℂ) / (tr (np (-pA) z) + pB) ^ 2 *
      (deriv tr (np (-pA) z) * ((((-pA) ^ 2 : ℝ) : ℂ) / (z + ((-pA : ℝ) : ℂ)) ^ 2))) z := fun z hz => by
    have h1 := (hdiff.differentiableAt (hO.isOpen.mem_nhds (hUV z hz))).hasDerivAt
    exact (np_deriv (htB _ (hUV z hz))).comp z (h1.comp z (hdA z hz))
  refine ⟨fun z => np pB (tr (np (-pA) z)), fun z hz => (hD z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw h
    have h1 := np_inj hpB0 (htB _ (hUV z hz)) (htB _ (hUV w hw)) h
    have h2 := trans_inj uA.plate uB.plate hO (hUV z hz) (hUV w hw) h1
    exact np_inj (neg_ne_zero.2 hpA0) (hUA' z hz) (hUA' w hw) h2
  · intro z hz
    show np pB (tr (np (-pA) (conj z))) = _
    rw [np_conj, show tr (conj (np (-pA) z)) = conj (tr (np (-pA) z)) from trans_conj uA.plate uB.plate hO (hUV z hz), np_conj]
  · exact fun z hz h => np_up hpB0 (trans_mem hO (hUV z hz) (np_up (neg_ne_zero.2 hpA0) h))
  · intro x hx
    obtain ⟨n, hn⟩ : ∃ n : ℝ, np (-pA) x = n := ⟨_, np_real ..⟩
    have hnV : (n : ℂ) ∈ V := hn ▸ hUV x hx
    have h1 := real_of (trans_real uA.plate uB.plate hO hnV)
    set m : ℝ := (trans gA gB n).re with hm
    have h2 : tr (np (-pA) x) = m := by rw [hn]; exact h1
    have h3 := trans_deriv uA.plate uB.plate hO hnV
    refine ⟨by show (np pB (tr (np (-pA) x))).im = 0; rw [h2, np_real, Complex.ofReal_im], ?_⟩
    rw [(hD x hx).deriv, h2, hn]
    have h4 : (m : ℂ) + pB ≠ 0 := add_ne (h2 ▸ htB _ (hUV x hx))
    have h5 : (x : ℂ) + ((-pA : ℝ) : ℂ) ≠ 0 := add_ne (hUA' x hx)
    have h6 : m + pB ≠ 0 := fun h => h4 (by exact_mod_cast h)
    have h7 : x + -pA ≠ 0 := fun h => h5 (by exact_mod_cast h)
    refine mul_pos ?_ (mul_pos h3 ?_)
    · have h8 : 0 < pB ^ 2 / (m + pB) ^ 2 := by positivity
      exact_mod_cast h8
    · have h8 : 0 < (-pA) ^ 2 / (x + -pA) ^ 2 := by have := neg_ne_zero.2 hpA0; positivity
      exact_mod_cast h8
  · intro z hz h
    have hn := np_hbar (neg_ne_zero.2 hpA0) h
    obtain ⟨h2, h3⟩ := h0 z hz h
    refine ⟨h2, ?_⟩
    have h4 : gB (tr (np (-pA) z)) = gA (np (-pA) z) := trans_eq uA.plate uB.plate hO (hUV z hz) hn
    have h5 := htB _ (hUV z hz)
    have h6 := out_ne sB hpB hqB hpB0 (hbar _ (hUV z hz) hn) h5
    rw [hgAe _ (hUV z hz), (hback z hz).2, hgB, mf_of h5, ← hjj _ h2 h3] at h4
    exact jp_inj hd2.ne' h6 (hq' _ h3) h4

end IGBlueprint.Lib.N67_1Fin
