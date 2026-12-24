import IGBlueprint.Lib.N11_4TgkThe
import IGBlueprint.Lib.N11_4Aco
import IGBlueprint.Lib.N11_4TffCmp

/-!
# Node 11.4, `LaneOrder`: two points on one connected set off both regions

`Pair a b Z g`: two charts of regions which agree in the open set `Z`, with the same goal `g ∈ Z`, at which both are locally connected.
`Pair.same_order`: if `a.f x` and `a.f x'` lie on a closed connected set off both regions and are seen from one connected part of `Z`, the change of the chart keeps
their order. Otherwise a crosscut from `x` to `x'` in both regions has the goal on both of its sides (`theta`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Tgk

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Aco (Good Goes)

/-- Two charts of regions which agree in `Z`, with the same tight goal. -/
structure Pair (a b : ChordData) (Z : Region) (g : Sph) : Prop where
  A : a.good
  B : b.good
  op : IsOpen Z
  agree : a.region ∩ Z = b.region ∩ Z
  mem : g ∈ Z
  goalA : a.f pole = g
  goalB : b.f pole = g
  tightA : LocalAt a.region g
  tightB : LocalAt b.region g

variable {a b : ChordData} {Z : Region} {g : Sph}

theorem not_goal (ha : a.good) (hg : a.f pole = g) (ht : LocalAt a.region g) (x : ℝ) : a.f (realPt x) ≠ g := fun e =>
  OnePoint.coe_ne_infty _ (fibre_unique_of_local ha.2.1 ha.2.2 ht (N7_3Fin.realPt_mem x) N4_5.pole_mem_closure_half e hg)

theorem goal_off (ha : a.good) (hg : a.f pole = g) : g ∉ a.region := fun k => by
  have h1 := N77_3Fin.Sup.ext_front ha.2.1 N4_5.pole_mem_closure_half N11_4Rtw.pole_off
  rw [ha.2.1.1.2.1.1.frontier_eq, hg] at h1
  exact h1.2 k

/-- The change of the chart in coordinates. -/
theorem chg {b : ChordData} {q : Sph} (hq : q ∈ b.region) :
    value (InverseOn b.f half q) ∈ H ∧ b.f (pt (value (InverseOn b.f half q))) = q := by
  obtain ⟨⟨w, hw, e⟩, h2⟩ := N11_4Tff.inv_mem hq
  rw [← e] at h2 ⊢
  exact ⟨hw, h2⟩

namespace Pair

theorem symm (h : Pair a b Z g) : Pair b a Z g := ⟨h.B, h.A, h.op, h.agree.symm, h.mem, h.goalB, h.goalA, h.tightB, h.tightA⟩

/-- **A point of the line over `Z` is good.** -/
theorem good (h : Pair a b Z g) {x : ℝ} (hx : a.f (realPt x) ∈ Z) : Good a b x := by
  constructor
  · filter_upwards [((h.A.2.1.2 _ (N7_3Fin.realPt_mem x)).tendsto.mono_left (nhdsWithin_mono _ subset_closure)).eventually (h.op.mem_nhds hx),
      eventually_mem_nhdsWithin] with z h1 h2
    exact (h.agree.subset ⟨⟨z, h2, rfl⟩, h1⟩).1
  · exact fun k => line_off h.A.2.1 (z := x) (show (0 : ℝ) ≤ (x : ℂ).im by simp) (fun k => absurd (show (0 : ℝ) < (x : ℂ).im from k) (by simp))
      (h.agree.symm.subset ⟨k, hx⟩).1

/-- The change of the chart near a point over `Z`. -/
theorem loc (h : Pair a b Z g) {x : ℝ} (hx : a.f (realPt x) ∈ Z) :
    ∃ ε > 0, ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Ioo (x - ε) (x + ε)) ∧
      ∀ t ∈ Ioo (x - ε) (x + ε), Goes a b t (ψ t) ∧ a.f (realPt t) ∈ Z := by
  have hc : Continuous fun t : ℝ => a.f (realPt t) :=
    h.A.2.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun t => N7_3Fin.realPt_mem t
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (h.op.preimage hc) x hx
  have h4 : ∀ t ∈ Ioo (x - ε) (x + ε), a.f (realPt t) ∈ Z := fun t ht =>
    h1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  obtain ⟨ψ, h2, h3⟩ := N11_4Aco.exists_line h.A h.B (fun t => h.goalB ▸ not_goal h.A h.goalA h.tightA t) (α := x - ε) (β := x + ε) fun t ht => h.good (h4 t ht)
  exact ⟨ε, hε, ψ, h2, fun t ht => ⟨h3 t ht, h4 t ht⟩⟩

/-- **A crosscut in both regions.** -/
theorem crosscut (h : Pair a b Z g) {O : Set ℂ} (hO : IsPreconnected O) (hOZ : O ⊆ H ∩ (a.f ∘ pt) ⁻¹' Z) {x x' : ℝ} (hx : a.f (realPt x) ∈ Z)
    (hx' : a.f (realPt x') ∈ Z) (nx : (𝓝[O] (x : ℂ)).NeBot) (nx' : (𝓝[O] (x' : ℂ)).NeBot) :
    ∃ M : Set ℂ, IsCompact M ∧ IsPreconnected M ∧ (x : ℂ) ∈ M ∧ (x' : ℂ) ∈ M ∧ ∀ w ∈ M, w = x ∨ w = x' ∨ (w ∈ H ∧ a.f (pt w) ∈ b.region) := by
  set W : Set ℂ := {z | z ∈ H ∧ a.f (pt z) ∈ b.region} with hW
  have Wo : IsOpen W := ((chart_cont h.A.2.1).mono H_sub).isOpen_inter_preimage N1_1.isOpen_H h.B.2.1.1.2.1.1
  have disc : ∀ y : ℝ, a.f (realPt y) ∈ Z → ∃ r > 0, ball (y : ℂ) r ∩ H ⊆ W := fun y hy => by
    have h3 : ∀ᶠ z : ℂ in 𝓝[H] (y : ℂ), a.f (pt z) ∈ b.region := by
      have : Tendsto pt (𝓝[H] (y : ℂ)) (𝓝[half] (realPt y)) := tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => ⟨z, hz, rfl⟩⟩
      exact this (h.good hy).1
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
    exact ⟨r, hr, fun z hz => ⟨hz.2, h4 hz⟩⟩
  obtain ⟨r, hr, r1⟩ := disc x hx
  obtain ⟨r', hr', r1'⟩ := disc x' hx'
  have pick : ∀ (y s : ℝ), 0 < s → (𝓝[O] (y : ℂ)).NeBot → ∃ o ∈ O, o ∈ ball (y : ℂ) s := fun y s hs hn => by
    obtain ⟨o, ho⟩ := (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds (y : ℂ) hs)) : O ∩ ball (y : ℂ) s ∈ 𝓝[O] (y : ℂ)) |> hn.nonempty_of_mem
    exact ⟨o, ho.1, ho.2⟩
  obtain ⟨o, ho, ho1⟩ := pick x r hr nx
  obtain ⟨o', ho', ho1'⟩ := pick x' r' hr' nx'
  have OW : O ⊆ W := fun w hw => ⟨(hOZ hw).1, (h.agree.subset ⟨mem_reg h.A.2.1 (hOZ hw).1, (hOZ hw).2⟩).1⟩
  have hj : JoinedIn W o o' := by
    have h3 : IsPreconnected (connectedComponentIn W o) := isPreconnected_connectedComponentIn
    have h4 := (Wo.connectedComponentIn (x := o)).isConnected_iff_isPathConnected.1 ⟨⟨o, mem_connectedComponentIn (OW ho)⟩, h3⟩
    exact (h4.joinedIn o (mem_connectedComponentIn (OW ho)) o' (hO.subset_connectedComponentIn ho OW ho')).mono (connectedComponentIn_subset _ _)
  obtain ⟨γ, hγ⟩ := hj
  have seg : ∀ (y : ℝ) (s : ℝ) (q : ℂ), 0 < s → ball (y : ℂ) s ∩ H ⊆ W → q ∈ ball (y : ℂ) s → q ∈ H → ∀ w ∈ segment ℝ (y : ℂ) q, w = y ∨ w ∈ W := by
    intro y s q hs hsW hq hqH w hw
    have hb := (convex_ball (y : ℂ) s).segment_subset (mem_ball_self hs) hq hw
    obtain ⟨t, t', ht, ht', htt, rfl⟩ := hw
    rcases ht'.eq_or_lt with k | k
    · left
      rw [← k, add_zero] at htt
      rw [← k, htt]; simp
    · refine Or.inr (hsW ⟨hb, ?_⟩)
      show 0 < (t • (y : ℂ) + t' • q).im
      have h3 : 0 < q.im := hqH
      simp only [Complex.real_smul, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, zero_add]
      positivity
  refine ⟨segment ℝ (x : ℂ) o ∪ range γ ∪ segment ℝ o' (x' : ℂ), ((N11_4Aco.seg_compact _ _).union (isCompact_range γ.continuous)).union (N11_4Aco.seg_compact _ _),
    ((convex_segment _ _).isPreconnected.union o (right_mem_segment _ _ _) (mem_range.2 ⟨0, γ.source⟩) (isPreconnected_range γ.continuous)).union o'
      (Or.inr (mem_range.2 ⟨1, γ.target⟩)) (left_mem_segment _ _ _) (convex_segment _ _).isPreconnected,
    Or.inl (Or.inl (left_mem_segment _ _ _)), Or.inr (right_mem_segment _ _ _), ?_⟩
  rintro w ((hw | ⟨t, rfl⟩) | hw)
  · exact (seg x r o hr r1 ho1 (hOZ ho).1 w hw).imp id Or.inr
  · exact Or.inr (Or.inr (hγ t))
  · rw [segment_symm] at hw; exact Or.inr (seg x' r' o' hr' r1' ho1' (hOZ ho').1 w hw)

/-- A ray to the right in the half plane leads to the goal of the second chart; near the goal the regions agree and are connected, so it is joined to the points
of the first region near the goal. -/
theorem to_goal (h : Pair a b Z g) {C L : Set Sph} (CA : Disjoint C a.region) (Lc : IsClosed L) (gL : g ∉ L) {v : ℂ} (hv : v ∈ H)
    (hK : ∀ s : ℝ, 0 ≤ s → b.f (pt (v + s)) ∉ C ∪ L) : ∀ᶠ r : ℝ in atTop, a.f (pt (r * Complex.I)) ∈ connectedComponentIn (C ∪ L)ᶜ (b.f (pt v)) := by
  have hA := h.A.2.1
  have hB := h.B.2.1
  have hs : ∀ s : ℝ, v + s ∈ H := fun s => show (0 : ℝ) < (v + s).im by simpa using (show (0 : ℝ) < v.im from hv)
  have h1 : a.region ∩ (Z ∩ Lᶜ) ∈ 𝓝[a.region] g :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (inter_mem (h.op.mem_nhds h.mem) (Lc.isOpen_compl.mem_nhds gL)))
  obtain ⟨W, W1, W2, W3⟩ := h.tightA _ h1
  have t1 : Tendsto (fun s : ℝ => pt (v + s)) atTop (𝓝[closure half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => subset_closure ⟨_, hs s, rfl⟩⟩
    have h2 : Tendsto (fun s : ℝ => v + (s : ℂ)) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (f := fun s : ℝ => s - ‖v‖) (fun s => ?_) (tendsto_atTop_add_const_right _ _ tendsto_id)
      have h3 : ‖(s : ℂ)‖ ≤ ‖v + s‖ + ‖v‖ := by simpa using norm_sub_le (v + (s : ℂ)) v
      rw [Complex.norm_real, Real.norm_eq_abs] at h3
      linarith [le_abs_self s]
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h2
    exact OnePoint.tendsto_coe_infty.comp h2
  have t2 : Tendsto (fun s : ℝ => b.f (pt (v + s))) atTop (𝓝 g) := by
    have := (hB.2 pole N4_5.pole_mem_closure_half).tendsto.comp t1
    rwa [h.goalB] at this
  have t3 : Tendsto (fun s : ℝ => b.f (pt (v + s))) atTop (𝓝[a.region] g) :=
    tendsto_nhdsWithin_iff.2 ⟨t2, (t2.eventually (h.op.mem_nhds h.mem)).mono fun s hZ => (h.agree.symm.subset ⟨mem_reg hB (hs s), hZ⟩).1⟩
  obtain ⟨s, hsW, hs0⟩ := ((t3.eventually W2).and (eventually_ge_atTop (0 : ℝ))).exists
  have c1 : IsPreconnected ((fun s : ℝ => b.f (pt (v + s))) '' Ici 0) := isPreconnected_Ici.image _
    ((chart_cont hB).comp (f := fun s : ℝ => v + (s : ℂ)) (by fun_prop) fun s _ => H_sub (hs s))
  have c2 := c1.union _ (mem_image_of_mem _ hs0) hsW W3
  have sub : (fun s : ℝ => b.f (pt (v + s))) '' Ici 0 ∪ W ⊆ (C ∪ L)ᶜ := by
    rintro w (⟨s, hs, rfl⟩ | hw)
    · exact hK s hs
    · exact fun k => k.elim (fun k => disjoint_left.1 CA k (W1 hw).1) (W1 hw).2.2
  have h0 : b.f (pt v) ∈ (fun s : ℝ => b.f (pt (v + s))) '' Ici 0 ∪ W := Or.inl ⟨0, self_mem_Ici, by simp⟩
  have t4 := far_up hA
  rw [h.goalA] at t4
  exact (t4.eventually W2).mono fun r hr => c2.subset_connectedComponentIn h0 sub (Or.inr hr)

/-- **Two points on one connected set off both regions keep their order.** -/
theorem same_order (h : Pair a b Z g) {C : Set Sph} (Cc : IsClosed C) (Cp : IsPreconnected C) (CA : Disjoint C a.region) (CB : Disjoint C b.region)
    {O : Set ℂ} (hO : IsPreconnected O) (hOZ : O ⊆ H ∩ (a.f ∘ pt) ⁻¹' Z) {x x' y y' : ℝ} (hx : a.f (realPt x) ∈ Z)
    (hx' : a.f (realPt x') ∈ Z) (nx : (𝓝[O] (x : ℂ)).NeBot) (nx' : (𝓝[O] (x' : ℂ)).NeBot) (hC : a.f (realPt x) ∈ C) (hC' : a.f (realPt x') ∈ C)
    (gy : Goes a b x y) (gy' : Goes a b x' y') (hlt : x < x') : y < y' := by
  classical
  by_contra! hyy
  have hA := h.A.2.1
  have hB := h.B.2.1
  obtain ⟨M, Mc, Mp, xM, xM', MW⟩ := h.crosscut hO hOZ hx hx' nx nx'
  have MH : ∀ w ∈ M, w = x ∨ w = x' ∨ w ∈ H := fun w hw => (MW w hw).imp_right (Or.imp_right And.left)
  have re0 : ∀ t : ℝ, (t : ℂ) ∈ Hc := fun t => show (0 : ℝ) ≤ (t : ℂ).im by simp
  have reH : ∀ t : ℝ, (t : ℂ) ∉ H := fun t k => absurd (show (0 : ℝ) < (t : ℂ).im from k) (by simp)
  have MHc : M ⊆ Hc := fun w hw => by
    rcases MH w hw with rfl | rfl | k
    exacts [re0 _, re0 _, H_sub k]
  -- the change of the chart
  set T : ℂ → ℂ := fun z => value (InverseOn b.f half (a.f (pt z))) with hT
  have T1 : ∀ z ∈ H, a.f (pt z) ∈ b.region → T z ∈ H ∧ b.f (pt (T z)) = a.f (pt z) := fun z _ hz => chg hz
  have Tl : ∀ t s : ℝ, Goes a b t s → Tendsto T (𝓝[H] (t : ℂ)) (𝓝 (s : ℂ)) := fun t s hg => by
    have h2 : Tendsto pt (𝓝[H] (t : ℂ)) (𝓝[half] (realPt t)) := tendsto_nhdsWithin_iff.2
      ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => ⟨z, hz, rfl⟩⟩
    exact (show Tendsto value (𝓝 (realPt s)) (𝓝 (value (realPt s))) from N1_1.continuousAt_value _).comp (hg.2.comp h2)
  have Tc : ∀ z ∈ H, a.f (pt z) ∈ b.region → ContinuousAt T z := fun z hz hzb => by
    have h1 : ContinuousAt (fun z : ℂ => a.f (pt z)) z := (chart_cont hA).continuousAt (mem_of_superset (N1_1.isOpen_H.mem_nhds hz) H_sub)
    have h2 : ContinuousAt (InverseOn b.f half) (a.f (pt z)) := (N11_4Tff.inv_cont h.B).continuousAt (hB.1.2.1.1.mem_nhds hzb)
    have h3 : ContinuousAt value (InverseOn b.f half (a.f (pt z))) := by
      obtain ⟨w, -, e⟩ := (N11_4Tff.inv_mem hzb).1
      rw [← e]; exact N1_1.continuousAt_value _
    exact ContinuousAt.comp (f := fun z : ℂ => a.f (pt z)) (g := fun q => value (InverseOn b.f half q)) (h3.comp h2) h1
  -- the crosscut in the second chart
  set T' : ℂ → ℂ := fun z => if z = x then (y : ℂ) else if z = x' then (y' : ℂ) else T z with hT'
  have T'x : T' x = y := ite_eq_left rfl
  have xx' : (x' : ℂ) ≠ x := fun e => hlt.ne' (Complex.ofReal_injective e)
  have T'x' : T' x' = y' := (ite_eq_right xx').trans (ite_eq_left rfl)
  have T'o : ∀ z ∈ H, T' z = T z := fun z hz => (ite_eq_right fun e : z = x => reH x (e ▸ hz)).trans (ite_eq_right fun e : z = x' => reH x' (e ▸ hz))
  have T'b : ∀ w ∈ M, b.f (pt (T' w)) = a.f (pt w) := fun w hw => by
    rcases MW w hw with rfl | rfl | ⟨k, k'⟩
    · rw [T'x]; exact gy.1
    · rw [T'x']; exact gy'.1
    · rw [T'o w k]; exact (T1 w k k').2
  have ends : ∀ (t s r : ℝ), (∀ w ∈ M, w ≠ (t : ℂ) → w = (r : ℂ) ∨ w ∈ H) → t ≠ r → Goes a b t s → T' t = s → ContinuousWithinAt T' M t := by
    intro t s r hr htr hg e
    have h1 : ContinuousWithinAt T' H t := by
      show Tendsto T' (𝓝[H] (t : ℂ)) (𝓝 (T' t))
      rw [e]; exact (Tl t s hg).congr' (eventually_mem_nhdsWithin.mono fun z hz => (T'o z hz).symm)
    have h2 : ContinuousWithinAt T' (insert (t : ℂ) H) t := h1.insert
    refine h2.mono_of_mem_nhdsWithin ?_
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds (show (t : ℂ) ≠ r from fun k => htr (Complex.ofReal_injective k)))] with w hw hw'
    by_cases k : w = t
    · exact Or.inl k
    · exact Or.inr ((hr w hw k).resolve_left hw')
  have T'c : ContinuousOn T' M := fun w hw => by
    rcases MW w hw with rfl | rfl | ⟨k, k'⟩
    · exact ends x y x' (fun w hw hne => (MH w hw).resolve_left hne) hlt.ne gy T'x
    · exact ends x' y' x (fun w hw hne => (MH w hw).elim Or.inl fun k => Or.inr (k.resolve_left hne)) hlt.ne' gy' T'x'
    · exact ((Tc w k k').congr ((N1_1.isOpen_H.mem_nhds k |> fun hh => mem_of_superset hh fun z hz => (T'o z hz).symm))).continuousWithinAt
  set N := T' '' M with hN
  have Nc : IsCompact N := Mc.image_of_continuousOn T'c
  have Nb : ∀ v ∈ N, (∃ w ∈ M, a.f (pt w) = b.f (pt v)) ∧ (v = y ∨ v = y' ∨ v ∈ H) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨w, hw, (T'b w hw).symm⟩, ?_⟩
    rcases MW w hw with rfl | rfl | ⟨k, k'⟩
    · exact Or.inl T'x
    · exact Or.inr (Or.inl T'x')
    · exact Or.inr (Or.inr (T'o w k ▸ (T1 w k k').1))
  -- a point of the line under the crosscut, which goes to the right of `y`
  obtain ⟨ε, hε, ψ, ψm, ψg⟩ := h.loc hx
  obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min (show x < x + ε by linarith) hlt)
  have htI : t ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, ht2.trans_le (min_le_left _ _)⟩
  have hxI : x ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  have hψ : y < ψ t := by rw [gy.uniq (ψg x hxI).1]; exact ψm hxI htI ht1
  obtain ⟨ρ, hρ, R, key⟩ := theta hA h.A.2.2 ht1 (ht2.trans_le (min_le_right _ _)) Mc Mp MH xM xM' Cc Cp CA hC hC'
  set K : Set Sph := C ∪ (fun z : ℂ => a.f (pt z)) '' M with hK
  have Kc : IsClosed K := Cc.union (Mc.image_of_continuousOn ((chart_cont hA).mono MHc)).isClosed
  -- the ray to the right avoids the crosscut
  obtain ⟨δ, hδ, hray⟩ : ∃ δ > 0, ∀ v ∈ ball (ψ t : ℂ) δ, ∀ s : ℝ, 0 ≤ s → v + s ∉ N := by
    set I : Set ℂ := Complex.ofReal '' Ici (ψ t) with hI
    have Ic : IsClosed I := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
    have hd : Disjoint N I := disjoint_left.2 fun v hv hvI => by
      obtain ⟨s, hs, rfl⟩ := hvI
      have hs : ψ t ≤ s := hs
      rcases (Nb _ hv).2 with k | k | k
      · linarith [Complex.ofReal_injective k]
      · linarith [Complex.ofReal_injective k]
      · exact reH s k
    obtain ⟨δ, hδ, hd⟩ := hd.exists_thickenings Nc Ic
    refine ⟨δ, hδ, fun v hv s hs hn => disjoint_left.1 hd (self_subset_thickening hδ _ hn) ?_⟩
    rw [mem_thickening_iff]
    refine ⟨(ψ t + s : ℝ), ⟨_, by show ψ t ≤ ψ t + s; linarith, rfl⟩, ?_⟩
    rw [mem_ball] at hv
    rw [Complex.ofReal_add, dist_add_right]; exact hv
  -- the point near `t`
  obtain ⟨P, ⟨⟨hP1, hP2⟩, hP3⟩, hPH⟩ := (((Tl t _ (ψg t htI).1).eventually (ball_mem_nhds _ hδ)).and (nhdsWithin_le_nhds (ball_mem_nhds (t : ℂ) hρ)) |>.and
    ((tendsto_nhdsWithin_iff.2 ⟨((OnePoint.continuous_coe : Continuous pt).tendsto (t : ℂ)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => (⟨z, hz, rfl⟩ : pt z ∈ half)⟩ : Tendsto pt (𝓝[H] (t : ℂ)) (𝓝[half] (realPt t))).eventually
        (h.good (ψg t htI).2).1) |>.and eventually_mem_nhdsWithin).exists
  obtain ⟨vH, vb⟩ := T1 P hPH hP3
  have gM : g ∉ (fun z : ℂ => a.f (pt z)) '' M := by
    rintro ⟨w, hw, k⟩
    rcases MH w hw with rfl | rfl | k'
    · exact not_goal h.A h.goalA h.tightA x k
    · exact not_goal h.A h.goalA h.tightA x' k
    · exact goal_off h.A h.goalA (k ▸ mem_reg hA k')
  have hS := h.to_goal CA (Mc.image_of_continuousOn ((chart_cont hA).mono MHc)).isClosed gM vH fun s hs => by
    have h1 : T P + s ∈ H := show (0 : ℝ) < (T P + s).im by simpa using (show (0 : ℝ) < (T P).im from vH)
    rintro (k | ⟨w, hw, k⟩)
    · exact disjoint_left.1 CB k (mem_reg hB h1)
    · have k : a.f (pt w) = b.f (pt (T P + s)) := k
      have h2 := (T'b w hw).trans k
      have h3 : T' w ∈ N := mem_image_of_mem _ hw
      have h4 : T' w ∈ H := by
        by_contra hn
        have h5 : T' w ∈ Hc := by
          rcases (Nb _ h3).2 with k | k | k
          · rw [k]; exact re0 _
          · rw [k]; exact re0 _
          · exact H_sub k
        exact line_off hB h5 hn (h2 ▸ mem_reg hB h1)
      exact hray _ hP1 s hs (OnePoint.coe_injective (hB.1.2.2.1.injOn ⟨_, h4, rfl⟩ ⟨_, h1, rfl⟩ h2) ▸ h3)
  rw [vb] at hS
  obtain ⟨R', hR'⟩ := Mc.isBounded.exists_norm_le
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := (hS.and ((eventually_gt_atTop 0).and ((eventually_gt_atTop R).and (eventually_gt_atTop R')))).exists
  have hn : ‖(r : ℂ) * Complex.I‖ = r := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr2.le]
  have hne : (connectedComponentIn Kᶜ (a.f (pt P))).Nonempty := ⟨_, hr1⟩
  exact key P hP2 hPH (r * Complex.I) (show (0 : ℝ) < ((r : ℂ) * Complex.I).im by simpa using hr2) (hr3.trans_eq hn.symm)
    (fun k => absurd (hR' _ k) (not_le.2 (hr4.trans_eq hn.symm))) _ Kc.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn
    (disjoint_left.2 fun w hw => connectedComponentIn_subset _ _ hw) (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)) hr1

end Pair

end IGBlueprint.Lib.N11_4Tgk
