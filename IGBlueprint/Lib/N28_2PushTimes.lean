import IGBlueprint.Lib.N28_2ContactDefs
import IGBlueprint.Lib.N28_2PlaneReg
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.DiskWindow

/-! # Node 28.2, `push_cap`, steps 3 and 4: the radius and the times

The radius `r'` is chosen from `u`, `v` and `r` alone, before the record. The old time `o` and the
incoming time `j` of the pushed record come from the intermediate value theorem applied to the two
helper time changes. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N27_5 (Lab Draw diskLaw0)

/-- What steps 3 and 4 give: the windows `[p₀, p₁]` and `[q₀, s]` of the true strand on which
the helper time changes are used, the old time `o` and the incoming time `j` of the pushed
record, and the neighbourhood property of the chart box `M`. -/
structure PushTimes {F : Frame} {p : Seed} {x : PlanePair p} {y : Draw} {t : ℝ}
    {K : ContactData F p x y t} {f : Fld F.V} (P : HelperPacket K f)
    (u v r : ℝ) (R : RecordCap) (M : Set ℂ) where
  p₀ : ℝ
  p₁ : ℝ
  q₀ : ℝ
  o : ℝ
  j : ℝ
  a_lt : K.a < p₀
  p_lt : p₁ < K.d
  o_mem : o ∈ Ioo p₀ p₁
  w_mem : K.w ∈ Ioo p₀ p₁
  u_le : K.u ≤ o
  o_le : o ≤ K.w
  b_lt : K.b < q₀
  q_lt : q₀ < K.s
  j_mem : j ∈ Ioc q₀ K.s
  t_le : t ≤ j
  follow₀ : ∀ ρ ∈ Icc p₀ p₁, K.f₀ ρ ∈ Ioo P.l P.r
  follow₁ : ∀ ρ ∈ Icc q₀ K.s, K.f₁ ρ ∈ Ioo P.m P.n
  range₀ : ∀ ρ ∈ Icc p₀ p₁, P.φ (K.f₀ ρ) < u
  range₁ : ∀ ρ ∈ Icc q₀ K.s, P.ψ (K.f₁ ρ) < v
  old_time : P.φ (K.f₀ o) = R.old
  inc_time : P.ψ (K.f₁ j) = R.incoming
  near₀ : ∀ m ∈ M, ∀ τ ∈ Icc 0 u, P.a.pos τ = m →
    τ ∈ Ioo (P.φ (K.f₀ p₀)) (P.φ (K.f₀ p₁))
  near₁ : ∀ m ∈ M, ∀ τ ∈ Icc 0 v, P.b.pos τ = m → P.ψ (K.f₁ q₀) < τ
  nbhd : ∀ m ∈ M, ∀ᶠ z in 𝓝 (P.C.map m), z ∈ points F.O ∧ dist z (x.1.η K.w) < r ∧
    z ∉ x.1.η '' Icc K.d K.b ∧ (∀ ρ ∈ Icc K.a K.d, x.1.η ρ = z → ρ ∈ Ioo p₀ p₁) ∧
    (∀ ρ ∈ Icc K.b K.s, x.1.η ρ = z → q₀ < ρ) ∧ z ≠ x.1.η K.S

namespace PushT

/-- A level set inside an open set stays inside it for nearby levels. -/
theorem near_fiber {f : ℝ → ℂ} {K U : Set ℝ} {z₀ : ℂ} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hU : IsOpen U) (h : ∀ x ∈ K, f x = z₀ → x ∈ U) :
    ∀ᶠ z in 𝓝 z₀, ∀ x ∈ K, f x = z → x ∈ U := by
  have hc : IsCompact (f '' (K \ U)) := (hK.diff hU).image_of_continuousOn (hf.mono diff_subset)
  have h0 : z₀ ∉ f '' (K \ U) := by
    rintro ⟨x, hx, hfx⟩
    exact hx.2 (h x hx.1 hfx)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h0] with z hz x hx hfx
  by_contra hxU
  exact hz ⟨x, ⟨hx, hxU⟩, hfx⟩

/-- The same for the value of a curve on the sphere, near a point of the half plane. -/
theorem near_time {c : Curve} {pos : ℝ → ℂ} (hpos : pos = value ∘ c.run) {v s₀ : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hinj : InjOn pos (Icc 0 v)) (hs : s₀ ∈ Icc 0 v) (hH : pos s₀ ∈ H)
    (hsU : s₀ ∈ U) : ∀ᶠ z in 𝓝 (pos s₀), ∀ τ ∈ Icc 0 v, pos τ = z → τ ∈ U := by
  have hc : IsCompact (c.run '' (Icc 0 v \ U)) :=
    (isCompact_Icc.diff hU).image (N17_2Window.continuous_run c)
  have h0 : pt (pos s₀) ∉ c.run '' (Icc 0 v \ U) := by
    rintro ⟨τ, hτ, hrun⟩
    have h1 : pos τ = pos s₀ := by
      rw [hpos]
      change value (c.run τ) = value (c.run s₀)
      rw [hrun, hpos]
      rfl
    exact hτ.2 (hinj hτ.1 hs h1 ▸ hsU)
  have h2 : IsOpen ((fun z : ℂ => pt z) ⁻¹' (c.run '' (Icc 0 v \ U))ᶜ) :=
    hc.isClosed.isOpen_compl.preimage OnePoint.continuous_coe
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  filter_upwards [h2.mem_nhds h0, hHo.mem_nhds hH] with z hz hzH τ hτ hzτ
  by_contra hτU
  refine hz ⟨τ, ⟨hτ, hτU⟩, ?_⟩
  have hv : value (c.run τ) = z := by rw [← hzτ, hpos]; rfl
  have h0H : (0 : ℂ) ∉ H := fun h => by
    have h' : (0 : ℝ) < (0 : ℂ).im := h
    simp at h'
  revert hv
  induction c.run τ using OnePoint.rec with
  | infty =>
    intro hv
    exact absurd (hv ▸ hzH : (value (OnePoint.infty) : ℂ) ∈ H) h0H
  | coe w =>
    intro hv
    exact congrArg _ (show w = z from hv)

theorem exists_Icc_of_eventually {Q : ℝ → Prop} {w : ℝ} (h : ∀ᶠ ρ in 𝓝 w, Q ρ) :
    ∃ p₀ p₁, p₀ < w ∧ w < p₁ ∧ ∀ ρ ∈ Icc p₀ p₁, Q ρ := by
  obtain ⟨l, u, hw, hs⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  refine ⟨(l + w) / 2, (w + u) / 2, by linarith [hw.1], by linarith [hw.2], fun ρ hρ => hs ?_⟩
  exact ⟨by linarith [hρ.1, hw.1], by linarith [hρ.2, hw.2]⟩

theorem exists_Icc_of_eventually_le {Q : ℝ → Prop} {w : ℝ} (h : ∀ᶠ ρ in 𝓝[≤] w, Q ρ) :
    ∃ q₀, q₀ < w ∧ ∀ ρ ∈ Icc q₀ w, Q ρ := by
  obtain ⟨l, hl, hs⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 h
  replace hl : l < w := hl
  exact ⟨(l + w) / 2, by linarith, fun ρ hρ => hs ⟨by linarith [hρ.1], hρ.2⟩⟩

/-- The helper passage passes through the image of the true time. -/
theorem follow_pos {C : GateChart} {k l r : ℝ} {a A : Passage} {φ : ℝ → ℝ}
    (h : N27_3.Follows C k a A l r φ) {x : ℝ} (hx : x ∈ Ioo l r) :
    A.pos (φ x) ∈ points C.cap ∧ C.map (A.pos (φ x)) = a.pos x := by
  obtain ⟨-, I, hI, -, τ, hτx, -, -, -, hpos, -⟩ := h.2.2 x hx
  have := hpos x (mem_of_mem_nhds hI)
  rwa [hτx] at this

/-- The origin lies in the closed half disk. -/
theorem zero_mem_closure_halfDisk : (0 : ℂ) ∈ closure (halfDisk 2) := by
  have h1 : Tendsto (fun n : ℕ => (Complex.I * (1 / ((n : ℝ) + 1) : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
    simpa using h2.const_mul Complex.I
  refine mem_closure_of_tendsto h1 (Eventually.of_forall fun n => ⟨?_, ?_⟩)
  · show 0 < (Complex.I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).im
    rw [Complex.mul_im]
    simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      one_mul, zero_add]
    positivity
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    linarith

end PushT

open PushT in
/-- Steps 3 and 4: the radius and the times. -/
theorem push_times {F : Frame} {p : Seed} {x : PlanePair p} {y : Draw} {t : ℝ}
    (hx : PlaneReg p x) (K : ContactData F p x y t) {f : Fld F.V} (P : HelperPacket K f)
    {u v r : ℝ} (hu : P.s < u) (hv : P.t' < v) (hau : P.a.gateArc u) (hbv : P.b.gateArc v)
    (hr : 0 < r) :
    ∃ r' > 0, ∀ R M Q q, capData P.C P.e P.a P.b P.s P.t' u v r' R M Q q →
      Nonempty (PushTimes P u v r R M) := by
  have hA : K.A.pos = x.1.η := (hx.strand K.i (F.m 0)).2.1
  have hB : K.B.pos = x.1.η := (hx.strand K.i (F.m 1)).2.1
  have hmeet : x.1.η K.w = x.1.η K.s := by
    have := K.meet hx
    rwa [hA, hB] at this
  obtain ⟨-, -, hCd, hCi, -, -, -, -⟩ := P.good
  have hcapo : IsOpen (points P.C.cap) := P.C.cap.isOpen
  -- order of the times
  have hcu : K.c < K.u := K.before.1
  have hut : K.u < t := K.before.2.1.1
  have hinjC : InjOn x.1.η (Ico K.u t) := K.before.2.1.2.2.1
  have hinjc : InjOn x.1.η (Ico K.c t) := K.before.2.2
  have hac : K.c < K.a := K.ha.1
  have hau' : K.a < K.u := K.ha.2
  have hud : K.u < K.d := K.hud
  have hdt : K.d < t := K.hdt
  have hdb : K.d < K.b := K.hb.1
  have hbt : K.b < t := K.hb.2
  have hts : t ≤ K.s := K.hs.1
  have hsS : K.s < K.S := K.hs.2
  have huw : K.u ≤ K.w := K.w_mem.1
  have hwd : K.w < K.d := K.w_mem.2
  -- the two helper time changes
  have hf0c : ContinuousOn K.f₀ (Icc K.a K.d) := K.ride₀.2.2.2.1
  have hf1c : ContinuousOn K.f₁ (Icc K.b K.s) := K.ride₁.2.2.2.1
  have hf0m : StrictMonoOn K.f₀ (Icc K.a K.d) := K.ride₀.2.2.1
  have hf1m : StrictMonoOn K.f₁ (Icc K.b K.s) := K.ride₁.2.2.1
  have hφ := P.fol₀
  have hψ := P.fol₁
  have hz0 : K.f₀ K.w ∈ Ioo P.l P.r := P.mem₀
  have hz1 : K.f₁ K.s ∈ Ioo P.m P.n := P.mem₁
  have hwI : Icc K.a K.d ∈ 𝓝 K.w := Icc_mem_nhds (hau'.trans_le huw) hwd
  have hbs : K.b < K.s := hbt.trans_le hts
  have ev0 : ∀ᶠ ρ in 𝓝 K.w, K.f₀ ρ ∈ Ioo P.l P.r ∧ ρ ∈ Ioo K.a K.d ∧ (t < K.s → K.u < ρ) ∧
      P.φ (K.f₀ ρ) < u := by
    have h1 : ContinuousAt K.f₀ K.w := hf0c.continuousAt hwI
    have h2 : ContinuousAt (fun ρ => P.φ (K.f₀ ρ)) K.w :=
      (hφ.2.1.continuousAt (Ioo_mem_nhds hz0.1 hz0.2)).comp h1
    refine (h1.eventually_mem (Ioo_mem_nhds hz0.1 hz0.2)).and
      (Filter.Eventually.and
        (show ∀ᶠ ρ in 𝓝 K.w, ρ ∈ Ioo K.a K.d from Ioo_mem_nhds (hau'.trans_le huw) hwd)
        (Filter.Eventually.and ?_ (h2.eventually_lt_const hu)))
    by_cases h : t < K.s
    · rcases K.hw with ⟨h', -⟩ | ⟨-, h', -⟩
      · exact absurd h' h.ne'
      · filter_upwards [Ioi_mem_nhds h'.1] with ρ hρ _
        exact hρ
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have ev1 : ∀ᶠ ρ in 𝓝[≤] K.s, K.f₁ ρ ∈ Ioo P.m P.n ∧ ρ ∈ Ioc K.b K.s ∧ (t < K.s → t < ρ) := by
    have h1 : ContinuousWithinAt K.f₁ (Iic K.s) K.s := by
      have := hf1c.continuousWithinAt (right_mem_Icc.2 hbs.le)
      rwa [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hbs] at this
    refine (h1.eventually_mem (Ioo_mem_nhds hz1.1 hz1.2)).and
      (Filter.Eventually.and
        (show ∀ᶠ ρ in 𝓝[≤] K.s, ρ ∈ Ioc K.b K.s from Ioc_mem_nhdsLE hbs) ?_)
    by_cases h : t < K.s
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with ρ hρ _
      exact hρ
    · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨p₀, p₁, hp0w, hwp1, hp⟩ := exists_Icc_of_eventually ev0
  obtain ⟨q₀, hq0s, hq⟩ := exists_Icc_of_eventually_le ev1
  set α : ℝ → ℝ := fun ρ => P.φ (K.f₀ ρ) with hα
  set β : ℝ → ℝ := fun ρ => P.ψ (K.f₁ ρ) with hβ
  have hpI : Icc p₀ p₁ ⊆ Icc K.a K.d := fun ρ h => Ioo_subset_Icc_self (hp ρ h).2.1
  have hqI : Icc q₀ K.s ⊆ Icc K.b K.s := fun ρ h => Ioc_subset_Icc_self (hq ρ h).2.1
  have hαm : StrictMonoOn α (Icc p₀ p₁) := fun ρ h ρ' h' hl =>
    hφ.1 (hp ρ h).1 (hp ρ' h').1 (hf0m (hpI h) (hpI h') hl)
  have hβm : StrictMonoOn β (Icc q₀ K.s) := fun ρ h ρ' h' hl =>
    hψ.1 (hq ρ h).1 (hq ρ' h').1 (hf1m (hqI h) (hqI h') hl)
  have hαc : ContinuousOn α (Icc p₀ p₁) :=
    hφ.2.1.comp (hf0c.mono hpI) fun ρ h => (hp ρ h).1
  have hβc : ContinuousOn β (Icc q₀ K.s) :=
    hψ.2.1.comp (hf1c.mono hqI) fun ρ h => (hq ρ h).1
  have hwp : K.w ∈ Icc p₀ p₁ := ⟨hp0w.le, hwp1.le⟩
  have hsq : K.s ∈ Icc q₀ K.s := right_mem_Icc.2 hq0s.le
  have hq0m : q₀ ∈ Icc q₀ K.s := left_mem_Icc.2 hq0s.le
  have hαη : ∀ ρ ∈ Icc p₀ p₁, P.a.pos (α ρ) ∈ points P.C.cap ∧ P.C.map (P.a.pos (α ρ)) = x.1.η ρ := by
    intro ρ h
    have h1 := follow_pos hφ (hp ρ h).1
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [(K.ride₀.2.2.2.2.1 ρ (hpI h)).2.2, hA]
  have hβη : ∀ ρ ∈ Icc q₀ K.s, P.b.pos (β ρ) ∈ points P.C.cap ∧ P.C.map (P.b.pos (β ρ)) = x.1.η ρ := by
    intro ρ h
    have h1 := follow_pos hψ (hq ρ h).1
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [(K.ride₁.2.2.2.2.1 ρ (hqI h)).2.2, hB]
  have hαw : α K.w = P.s := rfl
  have hβs : β K.s = P.t' := rfl
  set z₀ : ℂ := P.a.pos P.s with hz₀
  have hz₀c : z₀ ∈ points P.C.cap := (hαη K.w hwp).1
  have hz₀w : P.C.map z₀ = x.1.η K.w := (hαη K.w hwp).2
  have hbz : P.b.pos P.t' = z₀ := by
    refine hCi (hβη K.s hsq).1 hz₀c ?_
    exact ((hβη K.s hsq).2.trans hmeet.symm).trans hz₀w.symm
  have hsa : 0 < P.s := (hφ.2.2 _ hz0).1.1
  have htb : 0 < P.t' := (hψ.2.2 _ hz1).1.1
  -- helper times near the contact
  have hmono_mem : ∀ {γ : ℝ → ℝ} {c₀ c₁ c : ℝ}, StrictMonoOn γ (Icc c₀ c₁) → c₀ < c → c < c₁ →
      γ c ∈ Ioo (γ c₀) (γ c₁) := by
    intro γ c₀ c₁ c h h0 h1
    exact ⟨h ⟨le_rfl, (h0.trans h1).le⟩ ⟨h0.le, h1.le⟩ h0,
      h ⟨h0.le, h1.le⟩ ⟨(h0.trans h1).le, le_rfl⟩ h1⟩
  have E1 : ∀ᶠ z in 𝓝 z₀, ∀ τ ∈ Icc 0 u, P.a.pos τ = z → τ ∈ Ioo (α p₀) (α p₁) :=
    near_time (c := P.g.steps.line p.q P.g.x P.g.α P.H') (pos := P.a.pos) rfl isOpen_Ioo
      hau.2.2.1 ⟨hsa.le, hu.le⟩ (hau.2.2.2 ⟨hsa, hu.le⟩) (hmono_mem hαm hp0w hwp1)
  have E2 : ∀ᶠ z in 𝓝 z₀, ∀ τ ∈ Icc 0 v, P.b.pos τ = z → τ ∈ Ioi (β q₀) := by
    have := near_time (c := P.g.steps.line p.q P.g.y P.g.β P.H') (pos := P.b.pos) rfl isOpen_Ioi
      hbv.2.2.1 (s₀ := P.t') ⟨htb.le, hv.le⟩ (hbv.2.2.2 ⟨htb, hv.le⟩)
      (show β q₀ < β K.s from hβm hq0m hsq hq0s)
    rwa [hbz] at this
  -- the true side
  have hηc : Continuous x.1.η := hx.cont
  have hηS : x.1.η K.w ≠ x.1.η K.S := by
    intro h
    exact hsS.ne (K.inj ⟨hts, hsS.le⟩ ⟨hts.trans hsS.le, le_rfl⟩ (hmeet.symm.trans h))
  have hVO : ∀ᶠ z in 𝓝 (x.1.η K.w), z ∈ points F.O ∧ dist z (x.1.η K.w) < r ∧
      z ∉ x.1.η '' Icc K.d K.b ∧ (∀ ρ ∈ Icc K.a K.d, x.1.η ρ = z → ρ ∈ Ioo p₀ p₁) ∧
      (∀ ρ ∈ Icc K.b K.s, x.1.η ρ = z → ρ ∈ Ioi q₀) ∧ z ≠ x.1.η K.S := by
    have hwct : K.w ∈ Ico K.c t := ⟨(hcu.le).trans huw, hwd.trans hdt⟩
    have h1 : ∀ᶠ z in 𝓝 (x.1.η K.w), z ∈ points F.O :=
      F.O.isOpen.mem_nhds (K.inO (Or.inl K.w_mem'))
    have h2 : ∀ᶠ z in 𝓝 (x.1.η K.w), z ∉ x.1.η '' Icc K.d K.b := by
      refine (isCompact_Icc.image hηc).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨ρ, hρ, h⟩
      have := hinjC ⟨(hud.le).trans hρ.1, hρ.2.trans_lt hbt⟩ ⟨huw, hwd.trans hdt⟩ h
      exact absurd (this ▸ hρ.1) (not_le.2 hwd)
    have h3 : ∀ᶠ z in 𝓝 (x.1.η K.w), ∀ ρ ∈ Icc K.a K.d, x.1.η ρ = z → ρ ∈ Ioo p₀ p₁ := by
      refine near_fiber isCompact_Icc hηc.continuousOn isOpen_Ioo fun ρ hρ h => ?_
      have := hinjc ⟨(hac.le).trans hρ.1, hρ.2.trans_lt hdt⟩ hwct h
      exact this ▸ ⟨hp0w, hwp1⟩
    have h4 : ∀ᶠ z in 𝓝 (x.1.η K.w), ∀ ρ ∈ Icc K.b K.s, x.1.η ρ = z → ρ ∈ Ioi q₀ := by
      refine near_fiber isCompact_Icc hηc.continuousOn isOpen_Ioi fun ρ hρ h => ?_
      rcases lt_or_ge ρ t with hρt | hρt
      · have := hinjc ⟨(hac.trans (hau'.trans (hud.trans hdb))).le.trans hρ.1, hρt⟩ hwct h
        exact absurd (this ▸ hρ.1) (not_le.2 (hwd.trans hdb))
      · have := K.inj ⟨hρt, hρ.2.trans hsS.le⟩ ⟨hts, hsS.le⟩ (h.trans hmeet)
        exact this ▸ hq0s
    filter_upwards [h1, Metric.ball_mem_nhds (x.1.η K.w) hr, h2, h3, h4,
      isOpen_ne.mem_nhds hηS] with z h1 h1' h2 h3 h4 h5
    exact ⟨h1, Metric.mem_ball.1 h1', h2, h3, h4, h5⟩
  obtain ⟨ρV, hρV, hV⟩ := Metric.eventually_nhds_iff.1 hVO.eventually_nhds
  have hmapc : ContinuousAt P.C.map z₀ :=
    (hCd.differentiableAt (hcapo.mem_nhds hz₀c)).continuousAt
  have hnear : ∀ᶠ z in 𝓝 z₀, (∀ τ ∈ Icc 0 u, P.a.pos τ = z → τ ∈ Ioo (α p₀) (α p₁)) ∧
      (∀ τ ∈ Icc 0 v, P.b.pos τ = z → τ ∈ Ioi (β q₀)) ∧
      dist (P.C.map z) (x.1.η K.w) < ρV := by
    refine E1.and (E2.and ?_)
    have := hmapc.tendsto.eventually (Metric.ball_mem_nhds _ hρV)
    rw [hz₀w] at this
    exact this
  obtain ⟨r', hr', hN⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨r', hr', fun R M Q q h => ?_⟩
  obtain ⟨⟨hval, hcov, hfinv, -⟩, -, -, hMr, -, -, -, hqR, -, -, -, hqM, -, -, -⟩ := h
  obtain ⟨-, -, hold, -, hinc, ⟨xx, yy, hreal, -⟩, -, -, -, -, -⟩ := hval
  obtain ⟨-, -, -, -, -, hR0a, hR0b, -, -, -, -⟩ := hreal
  have hM : ∀ m ∈ M, (∀ τ ∈ Icc 0 u, P.a.pos τ = m → τ ∈ Ioo (α p₀) (α p₁)) ∧
      (∀ τ ∈ Icc 0 v, P.b.pos τ = m → τ ∈ Ioi (β q₀)) ∧
      dist (P.C.map m) (x.1.η K.w) < ρV := fun m hm => hN (Metric.mem_ball.1 (hMr hm))
  have h24 : closure (halfDisk 2) ⊆ closure (halfDisk 4) :=
    closure_mono (inter_subset_inter_right _ (Metric.ball_subset_ball (by norm_num)))
  have hz1M : R.chart.f 0 ∈ M := by
    rw [← hqR zero_mem_closure_halfDisk]
    exact interior_subset (hqM (h24 zero_mem_closure_halfDisk))
  -- the helper times lie in the range of the time changes
  have hincv : R.incoming ∈ Icc 0 v := ⟨hinc.1.le, (hinc.2.trans hfinv).le⟩
  have hsold : R.old ≤ P.s := hcov.1
  have htinc : P.t' ∈ Ico R.incoming R.finish := hcov.2.1
  have holdu : R.old ∈ Icc 0 u := ⟨hold.1.le, hsold.trans hu.le⟩
  have hold' : R.old ∈ Ioo (α p₀) (α p₁) := (hM _ hz1M).1 _ holdu hR0a.symm
  have hinc' : R.incoming ∈ Ioc (β q₀) (β K.s) :=
    ⟨(hM _ hz1M).2.1 _ hincv hR0b.symm, htinc.1⟩
  have hp01 : p₀ ≤ p₁ := (hp0w.trans hwp1).le
  obtain ⟨o, ho, hαo⟩ := intermediate_value_Ioo hp01 hαc hold'
  obtain ⟨j, hj, hβj⟩ := intermediate_value_Ioc hq0s.le hβc hinc'
  have hop : o ∈ Icc p₀ p₁ := Ioo_subset_Icc_self ho
  have hjq : j ∈ Icc q₀ K.s := Ioc_subset_Icc_self hj
  have how : o ≤ K.w := (hαm.le_iff_le hop hwp).1 (by rw [hαo, hαw]; exact hsold)
  have huo_tj : K.u ≤ o ∧ t ≤ j := by
    rcases K.hw with ⟨hst, hwu⟩ | ⟨hst, -, -⟩
    · obtain ⟨-, -, -, hfirst, -⟩ := P.ori
      obtain ⟨-, hsT, -, -, -, hdisj⟩ := hfirst
      have hαu : α K.u = P.s := (congrArg α hwu.symm).trans hαw
      have hβt : β t = P.t' := (congrArg β hst.symm).trans hβs
      have hsT' : P.s < P.φ P.T := by rw [← hαu]; exact hsT
      have hinct : R.incoming = P.t' := by
        refine le_antisymm htinc.1 (not_lt.1 fun hlt => ?_)
        have hbI : R.incoming ∈ P.b.I ∩ Iio (P.ψ (K.f₁ t)) := by
          refine ⟨⟨hinc.1, (hinc.2.trans hfinv).trans hbv.2.1⟩, ?_⟩
          show R.incoming < β t
          rw [hβt]
          exact hlt
        refine Set.disjoint_left.1 hdisj (mem_image_of_mem _ hbI) ?_
        refine ⟨R.old, ⟨⟨hold.1, hold.2.1⟩, hsold.trans hsT'.le⟩, ?_⟩
        exact hR0a.symm.trans hR0b
      have holds : R.old = P.s := by
        refine hau.2.2.1 holdu ⟨hsa.le, hu.le⟩ ?_
        exact hR0a.symm.trans (hR0b.trans (by rw [hinct]; exact hbz))
      have h1 : o = K.u := by
        have huI : K.u ∈ Icc p₀ p₁ := hwu ▸ hwp
        exact hαm.injOn hop huI (by rw [hαo, holds, hαu])
      have h2 : j = t := by
        have htI : t ∈ Icc q₀ K.s := ⟨(hq0s.trans_le hst.le).le, hst.ge⟩
        exact hβm.injOn hjq htI (by rw [hβj, hinct, hβt])
      exact ⟨h1.ge, h2.ge⟩
    · exact ⟨((hp o hop).2.2.1 hst).le, ((hq j hjq).2.2 hst).le⟩
  refine ⟨⟨p₀, p₁, q₀, o, j, (hp p₀ (left_mem_Icc.2 hp01)).2.1.1,
    (hp p₁ (right_mem_Icc.2 hp01)).2.1.2, ho, ⟨hp0w, hwp1⟩, huo_tj.1, how,
    (hq q₀ hq0m).2.1.1, hq0s, hj, huo_tj.2,
    fun ρ h => (hp ρ h).1, fun ρ h => (hq ρ h).1, fun ρ h => (hp ρ h).2.2.2, ?_,
    hαo, hβj, fun m hm => (hM m hm).1, fun m hm τ hτ h => (hM m hm).2.1 τ hτ h, ?_⟩⟩
  · intro ρ h
    have h1 : β ρ ≤ β K.s := (hβm.le_iff_le h hsq).2 h.2
    exact h1.trans_lt hv
  · intro m hm
    filter_upwards [hV (hM m hm).2.2] with z hz
    exact hz

end IGBlueprint.Lib.N28_2
