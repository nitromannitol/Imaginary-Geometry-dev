import IGBlueprint.Lib.N78_MuaReg
import IGBlueprint.Lib.N29_7FinPhase

/-!
# Node 78.1, `pair_agree_boundary`: arguments of divided differences with one leg on the real line

`extend_arg`: a continuous argument of `q` on a part of a star shaped set extends to the whole set. `leg_arg`: for a univalent `g : H → H` which is regular at the
real point `x` with value `p`, and an argument `S` of its divided differences (`Dia`) whose diagonal tends to 0 at `x`, `S (z, w)` tends to
`arg (g w - p) - arg (w - x)` as `z → x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint
open IGBlueprint.Lib.N78_Mua (star_log Reg quot_cont leg_lim H_open' real_cl real_bot)

theorem I_mem : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp

theorem H_conn : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected

/-- `H` with one real point is star shaped. -/
theorem star_insert (x : ℝ) {c : ℂ} (hc : c ∈ H) : StarConvex ℝ c (insert (x : ℂ) H) := by
  intro z hz a b ha hb hab
  have hc : 0 < c.im := hc
  rcases ha.eq_or_lt with h | h
  · rw [← h, show b = 1 by linarith]; simpa using hz
  · refine mem_insert_of_mem _ ?_
    have hz0 : 0 ≤ z.im := by
      rcases hz with rfl | hz
      · simp
      · exact le_of_lt hz
    show 0 < (a • c + b • z).im
    have : (a • c + b • z).im = a * c.im + b * z.im := by simp
    rw [this]; positivity

/-- **A continuous argument extends over a star shaped set.** -/
theorem extend_arg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S O : Set E} {a : E} (haO : a ∈ O) (hOS : O ⊆ S) (hO : IsPreconnected O)
    (hS : StarConvex ℝ a S) {q : E → ℂ} (hq : ContinuousOn q S) (h0 : ∀ x ∈ S, q x ≠ 0) {s : E → ℝ} (hs : ContinuousOn s O)
    (hsq : ∀ x ∈ O, ArgOf (s x) (q x)) : ∃ t : E → ℝ, ContinuousOn t S ∧ (∀ x ∈ S, ArgOf (t x) (q x)) ∧ ∀ x ∈ O, t x = s x := by
  obtain ⟨ℓ, l1, l2⟩ := star_log (hOS haO) hS hq h0
  have T1 : ContinuousOn (fun v => (ℓ v).im) S := Complex.continuous_im.comp_continuousOn l1
  have T2 : ∀ v ∈ S, ArgOf (ℓ v).im (q v) := fun v hv => by
    refine ⟨h0 v hv, ?_⟩
    rw [← l2 v hv, cis, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  obtain ⟨n, hn⟩ := N29_13Fin.lift_const hO ⟨a, haO⟩ hs (T1.mono hOS) hsq fun x hx => T2 x (hOS hx)
  refine ⟨fun v => (ℓ v).im + fullTurn * n, T1.add continuousOn_const, fun v hv => ?_, fun x hx => (hn x hx).symm⟩
  obtain ⟨h1, h2⟩ := T2 v hv
  refine ⟨h1, h2.trans ?_⟩
  have := N29_1.cis_sub_int_mul (ℓ v).im (-n)
  push_cast at this
  show _ = _ * cis ((ℓ v).im + fullTurn * (n : ℝ))
  rw [show (ℓ v).im + fullTurn * (n : ℝ) = (ℓ v).im - -(n : ℝ) * fullTurn by ring, this]

/-- A continuous argument of the divided differences of `g` on `H × H`, with the diagonal. -/
def Dia (g : ℂ → ℂ) (S : ℂ × ℂ → ℝ) : Prop := ContinuousOn S (H ×ˢ H) ∧ ∀ v ∈ H ×ˢ H, ArgOf (S v) (dslope g v.1 v.2)

theorem not_H (x : ℝ) : (x : ℂ) ∉ H := fun h => by have : (0 : ℝ) < ((x : ℂ)).im := h; simp at this

theorem ds_ne {g : ℂ → ℂ} {z w : ℂ} (h : z ≠ w) : dslope g z w = (g w - g z) / (w - z) := by
  rw [dslope_of_ne _ (Ne.symm h), slope_def_field]

/-- **Two charts.** The divided difference of `Φ` between `ψ z` and `w`, continued to a real point `x` where `ψ → p` and `Φ ∘ ψ → P`: the argument `L` seen from
the boundary point `P`. Far away it is near the one seen from an inner point. -/
theorem ext_leg {Φ ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hψ : ContinuousOn ψ H) (hm : MapsTo ψ H H) {x p : ℝ} {P : ℂ}
    (h1 : Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (p : ℂ))) (h2 : Tendsto (fun z => Φ (ψ z)) (𝓝[H] (x : ℂ)) (𝓝 P)) (hP : ∀ w ∈ H, Φ w ≠ P) {S : ℂ × ℂ → ℝ} (hS : Dia Φ S) :
    ∃ L : ℂ → ℝ, ContinuousOn L H ∧ (∀ w ∈ H, ArgOf (L w) ((Φ w - P) / (w - p))) ∧
      (∀ w ∈ H, Tendsto (fun z => S (ψ z, w)) (𝓝[H] (x : ℂ)) (𝓝 (L w))) ∧
      ∀ a ∈ H, ∃ R : ℝ, ∀ w ∈ H, R ≤ ‖w‖ → R ≤ ‖Φ w‖ → |L w - S (ψ a, w)| ≤ π / 2 := by
  classical
  have hHS : H ⊆ insert (x : ℂ) H := subset_insert _ _
  have hxS : (x : ℂ) ∈ insert (x : ℂ) H := mem_insert _ _
  have nx : ∀ z ∈ H, z ≠ x := fun z hz h => not_H x (h ▸ hz)
  set u : ℂ → ℂ := fun z => if z = x then p else ψ z with hu
  set v : ℂ → ℂ := fun z => if z = x then P else Φ (ψ z) with hv
  have ux : u x = p := ite_eq_left rfl
  have vx : v x = P := ite_eq_left rfl
  have uH : ∀ z ∈ H, u z = ψ z := fun z hz => ite_eq_right (nx z hz)
  have vH : ∀ z ∈ H, v z = Φ (ψ z) := fun z hz => ite_eq_right (nx z hz)
  -- continuity on `H` with the point
  have cont : ∀ {k k' : ℂ → ℂ} {c : ℂ}, k x = c → (∀ z ∈ H, k z = k' z) → ContinuousOn k' H → Tendsto k' (𝓝[H] (x : ℂ)) (𝓝 c) →
      ContinuousOn k (insert (x : ℂ) H) := by
    intro k k' c e1 e2 e3 e4 s hs
    rcases hs with rfl | hs
    · refine continuousWithinAt_insert_self.2 ?_
      show Tendsto k _ (𝓝 (k x)); rw [e1]
      exact e4.congr' (eventually_nhdsWithin_of_forall fun z hz => (e2 z hz).symm)
    · have h3 : ContinuousAt k' s := (e3 s hs).continuousAt (H_open'.mem_nhds hs)
      refine (h3.congr ?_).continuousWithinAt
      filter_upwards [H_open'.mem_nhds hs] with z hz using (e2 z hz).symm
  have uc : ContinuousOn u (insert (x : ℂ) H) := cont ux uH hψ h1
  have vc : ContinuousOn v (insert (x : ℂ) H) := cont vx vH (hd.continuousOn.comp hψ hm) h2
  set q : ℂ × ℂ → ℂ := fun z => if z.1 ∈ H then dslope Φ (ψ z.1) z.2 else (Φ z.2 - P) / (z.2 - p) with hq
  have qH : ∀ z ∈ H, ∀ w, q (z, w) = dslope Φ (ψ z) w := fun z hz w => ite_eq_left hz
  have qx : ∀ w, q (x, w) = (Φ w - P) / (w - p) := fun w => ite_eq_right (not_H x)
  have wp : ∀ w ∈ H, w - p ≠ 0 := fun w hw => sub_ne_zero.2 fun h => not_H p (h ▸ hw)
  have qne : ∀ z ∈ insert (x : ℂ) H, ∀ w ∈ H, u z ≠ w → q (z, w) = (Φ w - v z) / (w - u z) := by
    rintro z (rfl | hz) w hw h
    · rw [qx, ux, vx]
    · rw [qH z hz, uH z hz, vH z hz]; rw [uH z hz] at h; exact ds_ne h
  have hds := N29_5Fin.continuousOn_dslope H_open' hd
  have hds0 : ∀ v ∈ H ×ˢ H, dslope Φ v.1 v.2 ≠ 0 := fun v hv => (hS.2 v hv).1
  have qc : ContinuousOn q (insert (x : ℂ) H ×ˢ H) := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw : w ∈ H := hw
    by_cases h : u z = w
    · have hzH : z ∈ H := by
        rcases hz with hz | hz
        · have hz : z = x := hz
          rw [hz, ux] at h; exact absurd hw (h ▸ not_H p)
        · exact hz
      have c1 : ContinuousAt (fun s : ℂ × ℂ => dslope Φ (ψ s.1) s.2) (z, w) := by
        have := (hds (ψ z, w) ⟨hm hzH, hw⟩).continuousAt ((H_open'.prod H_open').mem_nhds ⟨hm hzH, hw⟩)
        refine ContinuousAt.comp (g := fun s : ℂ × ℂ => dslope Φ s.1 s.2) (f := fun s : ℂ × ℂ => (ψ s.1, s.2)) (x := (z, w)) this ?_
        exact (ContinuousAt.comp (g := ψ) (f := Prod.fst) (x := (z, w)) ((hψ z hzH).continuousAt (H_open'.mem_nhds hzH)) continuousAt_fst).prodMk continuousAt_snd
      refine (c1.congr ?_).continuousWithinAt
      filter_upwards [(H_open'.prod H_open').mem_nhds (show ((z, w) : ℂ × ℂ) ∈ H ×ˢ H from ⟨hzH, hw⟩)] with s hs
      exact (qH s.1 hs.1 s.2).symm
    · have a1 : ContinuousWithinAt (fun s : ℂ × ℂ => u s.1) (insert (x : ℂ) H ×ˢ H) (z, w) :=
        (uc z hz).comp (g := u) (f := Prod.fst) (x := (z, w)) continuousWithinAt_fst fun s hs => hs.1
      have a2 : ContinuousWithinAt (fun s : ℂ × ℂ => v s.1) (insert (x : ℂ) H ×ˢ H) (z, w) :=
        (vc z hz).comp (g := v) (f := Prod.fst) (x := (z, w)) continuousWithinAt_fst fun s hs => hs.1
      have a3 : ContinuousWithinAt (fun s : ℂ × ℂ => Φ s.2) (insert (x : ℂ) H ×ˢ H) (z, w) :=
        (hd.continuousOn w hw).comp (g := Φ) (f := Prod.snd) (x := (z, w)) continuousWithinAt_snd fun s hs => hs.2
      have a4 : ∀ᶠ s in 𝓝[insert (x : ℂ) H ×ˢ H] ((z, w) : ℂ × ℂ), u s.1 ≠ s.2 := 
        (a1.prodMk continuousWithinAt_snd).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)
      refine ((a3.sub a2).div (continuousWithinAt_snd.sub a1) (sub_ne_zero.2 (Ne.symm h))).congr_of_eventuallyEq ?_ (qne z hz w hw h)
      filter_upwards [a4, self_mem_nhdsWithin] with s hs hs' using qne s.1 hs'.1 s.2 hs'.2 hs
  have q0 : ∀ s ∈ insert (x : ℂ) H ×ˢ H, q s ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz | hz, hw⟩
    · have hz : z = x := hz
      rw [hz, qx]; exact div_ne_zero (sub_ne_zero.2 (hP w hw)) (wp w hw)
    · have hz : z ∈ H := hz
      rw [qH z hz]; exact hds0 (ψ z, w) ⟨hm hz, hw⟩
  have hHc : StarConvex ℝ Complex.I H := (convex_halfSpace_im_gt 0).starConvex I_mem
  obtain ⟨t, t1, t2, t3⟩ := extend_arg (S := insert (x : ℂ) H ×ˢ H) (O := H ×ˢ H) (a := (Complex.I, Complex.I)) ⟨I_mem, I_mem⟩ (prod_mono hHS Subset.rfl)
    (H_conn.prod H_conn) ((star_insert x I_mem).prod hHc) qc q0 (s := fun s => S (ψ s.1, s.2))
    (hS.1.comp ((hψ.comp continuousOn_fst fun s hs => hs.1).prodMk continuousOn_snd) fun s hs => ⟨hm hs.1, hs.2⟩)
    (fun s hs => by
      have := hS.2 (ψ s.1, s.2) ⟨hm hs.1, hs.2⟩
      show ArgOf _ (q (s.1, s.2)); rw [qH s.1 hs.1]; exact this)
  refine ⟨fun w => t (x, w), t1.comp (by fun_prop) fun w hw => ⟨hxS, hw⟩, fun w hw => ?_, fun w hw => ?_, fun a ha => ?_⟩
  · rw [← qx]; exact t2 (x, w) ⟨hxS, hw⟩
  · have h3 : ContinuousWithinAt (fun z : ℂ => t (z, w)) (insert (x : ℂ) H) x :=
      (t1 (x, w) ⟨hxS, hw⟩).comp (f := fun z : ℂ => (z, w)) (by fun_prop) fun z hz => ⟨hz, hw⟩
    exact (h3.tendsto.mono_left (nhdsWithin_mono _ hHS)).congr' (eventually_nhdsWithin_of_forall fun z hz => t3 (z, w) ⟨hz, hw⟩)
  · -- the segment from `a` to the point
    set K : Set ℂ := segment ℝ a (x : ℂ) with hK
    have hKS : K ⊆ insert (x : ℂ) H := by
      rintro _ ⟨r, s, hr, hs, hrs, rfl⟩; exact star_insert x ha hxS hr hs hrs
    have hKc : IsCompact K := by
      rw [hK, segment_eq_image']
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨C, hC⟩ := (hKc.image_of_continuousOn (uc.mono hKS)).isBounded.exists_norm_le
    obtain ⟨C', hC'⟩ := (hKc.image_of_continuousOn (vc.mono hKS)).isBounded.exists_norm_le
    have hC0 : ∀ z ∈ K, ‖u z‖ ≤ |C| + |C'| := fun z hz => (hC _ ⟨z, hz, rfl⟩).trans (by linarith [le_abs_self C, abs_nonneg C'])
    have hC0' : ∀ z ∈ K, ‖v z‖ ≤ |C| + |C'| := fun z hz => (hC' _ ⟨z, hz, rfl⟩).trans (by linarith [le_abs_self C', abs_nonneg C])
    set c := |C| + |C'| with hc
    have c0 : 0 ≤ c := by positivity
    refine ⟨9 * c + 1, fun w hw r1 r2 => ?_⟩
    have haK : a ∈ K := left_mem_segment _ _ _
    have hxK : (x : ℂ) ∈ K := right_mem_segment _ _ _
    -- the quotients
    have near : ∀ {b y y' : ℂ}, 9 * c + 1 ≤ ‖b‖ → ‖y‖ ≤ c → ‖y'‖ ≤ c → b - y ≠ 0 ∧ ‖(b - y') / (b - y) - 1‖ ≤ 1 / 4 := by
      intro b y y' e1 e2 e3
      have e4 : 8 * c + 1 ≤ ‖b - y‖ := by linarith [norm_sub_norm_le b y]
      have e5 : 0 < ‖b - y‖ := by linarith
      have e6 : b - y ≠ 0 := norm_pos_iff.1 e5
      refine ⟨e6, ?_⟩
      rw [div_sub_one e6, norm_div, div_le_iff₀ e5]
      have : ‖b - y' - (b - y)‖ ≤ 2 * c := by
        rw [show b - y' - (b - y) = y - y' by ring]; linarith [norm_sub_le y y']
      linarith
    have hne : ∀ z ∈ K, u z ≠ w := fun z hz h => (near r1 (hC0 z hz) (hC0 z hz)).1 (sub_eq_zero.2 h.symm)
    have rat : ∀ z ∈ K, 0 < (q (z, w) / q (a, w)).re := fun z hz => by
      obtain ⟨n1, n2⟩ := near r2 (hC0' a haK) (hC0' z hz)
      obtain ⟨n3, n4⟩ := near r1 (hC0 z hz) (hC0 a haK)
      obtain ⟨n5, -⟩ := near r1 (hC0 a haK) (hC0 a haK)
      have e : q (z, w) / q (a, w) = (Φ w - v z) / (Φ w - v a) * ((w - u a) / (w - u z)) := by
        rw [qne z (hKS hz) w hw (hne z hz), qne a (hKS haK) w hw (hne a haK)]; field_simp
      set A := (Φ w - v z) / (Φ w - v a)
      set B := (w - u a) / (w - u z)
      have e2 : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by ring
      have e3 : ‖A * B - 1‖ < 1 := by
        rw [e2]
        have b1 := norm_add₃_le (a := (A - 1) * (B - 1)) (b := A - 1) (c := B - 1)
        rw [norm_mul] at b1
        have b2 : ‖A - 1‖ * ‖B - 1‖ ≤ 1 / 4 * (1 / 4) := mul_le_mul n2 n4 (norm_nonneg _) (by norm_num)
        linarith
      have e4 := (abs_le.1 (Complex.abs_re_le_norm (A * B - 1))).1
      rw [e]
      simp only [Complex.sub_re, Complex.one_re] at e4
      linarith
    have kc : IsPreconnected K := (convex_segment _ _).isPreconnected
    have cz : ContinuousOn (fun z : ℂ => t (z, w)) K := t1.comp (by fun_prop) fun z hz => ⟨hKS hz, hw⟩
    have cq : ContinuousOn (fun z : ℂ => q (z, w) / q (a, w)) K :=
      (qc.comp (f := fun z : ℂ => (z, w)) (by fun_prop) fun z hz => ⟨hKS hz, hw⟩).div_const _
    obtain ⟨n, hn⟩ := N29_13Fin.lift_const kc ⟨a, haK⟩ (f := fun z => t (z, w) - t (a, w)) (g := fun z => (q (z, w) / q (a, w)).arg) (B := fun z => q (z, w) / q (a, w))
      (cz.sub continuousOn_const) (fun z hz => ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun z : ℂ => q (z, w) / q (a, w)) (Complex.continuousAt_arg (Or.inl (rat z hz))) (cq z hz))
      (fun z hz => argOf_div (t2 (z, w) ⟨hKS hz, hw⟩) (t2 (a, w) ⟨hKS haK, hw⟩))
      fun z hz => argOf_arg fun h => by have := rat z hz; rw [h] at this; simp at this
    have n0 : fullTurn * (n : ℝ) = 0 := by
      have := hn a haK
      simp only [sub_self] at this
      rw [div_self (q0 (a, w) ⟨hKS haK, hw⟩), Complex.arg_one] at this
      linarith
    have := hn x hxK
    rw [n0, add_zero, t3 (a, w) ⟨ha, hw⟩] at this
    show |t (x, w) - S (ψ a, w)| ≤ π / 2
    rw [this]
    exact Complex.abs_arg_le_pi_div_two_iff.2 (rat x hxK).le

/-- **One leg at a regular point.** -/
theorem leg_arg {g : ℂ → ℂ} {x p : ℝ} (hd : DifferentiableOn ℂ g H) (hm : MapsTo g H H) (hx : Reg g x p) {S : ℂ × ℂ → ℝ}
    (hS : Dia g S) (h0 : Tendsto (fun z => S (z, z)) (𝓝[H] (x : ℂ)) (𝓝 0)) {w : ℂ} (hw : w ∈ H) :
    Tendsto (fun z => S (z, w)) (𝓝[H] (x : ℂ)) (𝓝 ((g w - p).arg - (w - x).arg)) := by
  classical
  have hHS : H ⊆ insert (x : ℂ) H := subset_insert _ _
  have hxS : (x : ℂ) ∈ insert (x : ℂ) H := mem_insert _ _
  have lim := hx.lim
  obtain ⟨G, x1, x2, x3, x4, x5⟩ := hx
  set f : ℂ → ℂ := fun z => if z = x then p else g z with hf
  set D : ℂ → ℂ := fun z => if z = x then deriv G x else deriv g z with hD
  have fx : f x = p := ite_eq_left rfl
  have Dx : D x = deriv G x := ite_eq_left rfl
  have fH : ∀ z ∈ H, f z = g z ∧ D z = deriv g z := fun z hz => by
    have n1 : z ≠ x := fun h => not_H x (h ▸ hz)
    exact ⟨ite_eq_right n1, ite_eq_right n1⟩
  have model : ∀ s ∈ insert (x : ℂ) H, ∃ G : ℂ → ℂ, AnalyticAt ℂ G s ∧ (∀ᶠ z in 𝓝[insert (x : ℂ) H] s, f z = G z) ∧
      ∀ᶠ z in 𝓝[insert (x : ℂ) H] s, D z = deriv G z := by
    rintro s (rfl | hs)
    · have h4 : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ H → g z = G z := eventually_nhdsWithin_iff.1 x5
      refine ⟨G, x1, ?_, ?_⟩ <;> refine eventually_nhdsWithin_iff.2 ?_ <;> filter_upwards [h4.eventually_nhds] with z h6 h8
      · rcases h8 with rfl | h8
        · exact fx.trans x2.symm
        · rw [(fH z h8).1]; exact h6.self_of_nhds h8
      · rcases h8 with rfl | h8
        · exact Dx
        · rw [(fH z h8).2]
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [h6, H_open'.mem_nhds h8] with u h9 h10 using h9 h10
    · refine ⟨g, hd.analyticAt (H_open'.mem_nhds hs), ?_, ?_⟩ <;> refine mem_nhdsWithin_of_mem_nhds ?_ <;>
        filter_upwards [H_open'.mem_nhds hs] with z hz
      exacts [(fH z hz).1, (fH z hz).2]
  set q : ℂ × ℂ → ℂ := fun v => if v.1 = v.2 then D v.1 else (f v.2 - f v.1) / (v.2 - v.1) with hq
  have qc := quot_cont model
  have qH : ∀ z ∈ H, ∀ w ∈ H, q (z, w) = dslope g z w := fun z hz w hw => by
    show (if z = w then D z else (f w - f z) / (w - z)) = _
    rcases eq_or_ne z w with rfl | h
    · rw [ite_eq_left rfl, (fH z hz).2, dslope_same]
    · rw [ite_eq_right h, (fH z hz).1, (fH w hw).1, ds_ne h]
  have qx : ∀ w ∈ H, q (x, w) = (g w - p) / (w - x) := fun w hw => by
    show (if (x : ℂ) = w then D x else (f w - f x) / (w - x)) = _
    rw [ite_eq_right (fun h => not_H x (by rw [h]; exact hw)), (fH w hw).1, fx]
  have gp : ∀ w ∈ H, g w ≠ p := fun w hw h => not_H p (by rw [← h]; exact hm hw)
  have xw : ∀ w ∈ H, w ≠ (x : ℂ) := fun w hw h => not_H x (h ▸ hw)
  have q0 : ∀ v ∈ insert (x : ℂ) H ×ˢ insert (x : ℂ) H, q v ≠ 0 := by
    rintro ⟨a, b⟩ ⟨ha | ha, hb | hb⟩
    · have ha : a = x := ha
      have hb : b = x := hb
      show (if a = b then D a else (f b - f a) / (b - a)) ≠ 0
      rw [ite_eq_left (ha.trans hb.symm), ha, Dx]; intro h; rw [h] at x4; simp at x4
    · have ha : a = x := ha
      rw [ha, qx b hb]; exact div_ne_zero (sub_ne_zero.2 (gp b hb)) (sub_ne_zero.2 (xw b hb))
    · have hb : b = x := hb
      have ha : a ∈ H := ha
      show (if a = b then D a else (f b - f a) / (b - a)) ≠ 0
      rw [hb, ite_eq_right (xw a ha), (fH a ha).1, fx]
      exact div_ne_zero (sub_ne_zero.2 (gp a ha).symm) (sub_ne_zero.2 (xw a ha).symm)
    · rw [qH a ha b hb]; exact (hS.2 (a, b) ⟨ha, hb⟩).1
  obtain ⟨t, t1, t2, t3⟩ := extend_arg (S := insert (x : ℂ) H ×ˢ insert (x : ℂ) H) (O := H ×ˢ H) (a := (Complex.I, Complex.I)) ⟨I_mem, I_mem⟩
    (prod_mono hHS hHS) (H_conn.prod H_conn) ((star_insert x I_mem).prod (star_insert x I_mem)) qc q0 hS.1
    (fun s hs => by show ArgOf _ (q (s.1, s.2)); rw [qH s.1 hs.1 s.2 hs.2]; exact hS.2 s hs)
  have mono : 𝓝[H] (x : ℂ) ≤ 𝓝[insert (x : ℂ) H] (x : ℂ) := nhdsWithin_mono _ hHS
  have hb : (𝓝[H] (x : ℂ)).NeBot := real_bot x
  have txx : t (x, x) = 0 := by
    refine tendsto_nhds_unique (((t1.comp (f := fun z : ℂ => (z, z)) (by fun_prop) fun z hz => ⟨hz, hz⟩) x hxS).tendsto.mono_left mono) (h0.congr' ?_)
    exact eventually_nhdsWithin_of_forall fun z hz => (t3 (z, z) ⟨hz, hz⟩).symm
  have key : t (x, w) = (g w - p).arg - (w - x).arg := by
    have := leg_lim (ψ := g) (Q := fun z => q (x, z)) (g := fun z => t (x, z)) (x := x) (p := p) (z₀ := w) (c := t (x, w)) (k := 0) (v := g w) hm
      (t1.comp (f := fun z : ℂ => ((x : ℂ), z)) (by fun_prop) fun z hz => ⟨hxS, hHS hz⟩) hd.continuousOn
      (fun z hz => t2 _ ⟨hxS, hHS hz⟩) qx ?_ (subset_closure hw) (xw w hw) (hd.continuousOn w hw) (gp w hw)
      ((((t1.comp (f := fun z : ℂ => ((x : ℂ), z)) (by fun_prop) fun z hz => ⟨hxS, hz⟩) w (hHS hw)).tendsto).mono_left (nhdsWithin_mono _ hHS))
    · rw [this]; simp
    · have h3 := (((t1.comp (f := fun z : ℂ => ((x : ℂ), z)) (by fun_prop) fun z hz => ⟨hxS, hz⟩) x hxS).tendsto).mono_left mono
      simp only [Function.comp_def] at h3
      rw [txx] at h3; simpa using h3
  rw [← key]
  refine (((t1.comp (f := fun z : ℂ => (z, w)) (by fun_prop) fun z hz => ⟨hz, hHS hw⟩) x hxS).tendsto.mono_left mono).congr' ?_
  exact eventually_nhdsWithin_of_forall fun z hz => t3 (z, w) ⟨hz, hw⟩

end IGBlueprint.Lib.N78_Mue
