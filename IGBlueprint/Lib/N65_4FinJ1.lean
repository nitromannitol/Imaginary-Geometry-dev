import IGBlueprint.Lib.N65_3FinCvg
import IGBlueprint.Lib.N65_4FinRay
import IGBlueprint.Lib.N47_3FinNec

/-!
# Node 65.4, `PushStep`: covered rays

`cvd_part`: a part of a covered curve is covered. `crv_sub`: a common arc of two rays gives a piece of the codes. `ray_cvd`: a ray whose germs are germs of the
rays from a list is covered by the codes of the list. `cvd_ray`: from the coverage in a chart back to the germs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Trk)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_4Fin (Clock mem0 mem1)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg Fol LocArc)
open IGBlueprint.Lib.N63_1Fin (Cvd)
open IGBlueprint.Lib.N61_4Fin (part_clock clock_all lin_mem lin_surj)
open IGBlueprint.Lib.N30_1PrefixParts (prefixParam)

local notation "𝕀" => unitInterval

/-- A part of a curve inside a larger part. -/
theorem part_sub (X : Curve) {a b A B : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hA : a ≤ A) (hAB : A ≤ B) (hB : B ≤ b) :
    (X.part A B).subarc (X.part a b) := by
  obtain ⟨φ, cφ⟩ := part_clock X ha hab.le hb
  obtain ⟨x, hx, ex⟩ := lin_surj hab (y := A) ⟨hA, hAB.trans hB⟩
  obtain ⟨y, hy, ey⟩ := lin_surj hab (y := B) ⟨hA.trans hAB, hB⟩
  have hxy : x ≤ y := le_of_mul_le_mul_left (by linarith) (show 0 < b - a by linarith)
  refine ⟨φ x, cφ.mem hx, φ y, ⟨cφ.mono hxy, (cφ.mem hy).2⟩, ?_⟩
  rw [N47_2Fin.part_of hxy cφ.cont.continuousOn (cφ.mono.monotoneOn _) fun t ht => cφ.run t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩]
  refine N1_2.ofFun_congr fun s _ => ?_
  show X.run _ = X.run _
  congr 1
  rw [← ex, ← ey]; ring

/-- **A part of a covered curve is covered.** -/
theorem cvd_part {X : Curve} {Ψ : SphereMap} {ι : Type} {R : ι → Curve} (h : Cvd X Ψ R) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hΨ : ContinuousOn Ψ half) : Cvd (X.part a b) Ψ R := by
  intro r u v h1 h2 h3 h4 h5
  obtain ⟨φ, cφ⟩ := part_clock X ha hab.le hb
  have hd : 0 < b - a := by linarith
  obtain ⟨r₀, hr₀, er⟩ := cφ.surj (y := (r : ℝ)) ⟨h1.le, by linarith⟩
  obtain ⟨u₀, hu₀, eu⟩ := cφ.surj (y := (u : ℝ)) ⟨by linarith, by linarith⟩
  obtain ⟨v₀, hv₀, ev⟩ := cφ.surj (y := (v : ℝ)) ⟨by linarith, h4.le⟩
  have lt : ∀ {x y : ℝ}, φ x < φ y → x < y := fun h => not_le.1 fun h' => h.not_ge (cφ.mono h')
  have l1 : r₀ < u₀ := lt (by rw [er, eu]; exact h2)
  have l2 : u₀ < v₀ := lt (by rw [eu, ev]; exact h3)
  have l3 : v₀ < 1 := lt (by rw [ev, cφ.one]; exact h4)
  have hin : ∀ x ∈ Icc r₀ v₀, X.run (a + (b - a) * x) ∈ half := fun x hx => by
    rw [← cφ.run x ⟨hr₀.1.trans hx.1, hx.2.trans hv₀.2⟩]
    exact h5 ⟨_, ⟨er ▸ cφ.mono hx.1, ev ▸ cφ.mono hx.2⟩, rfl⟩
  set A := a + (b - a) * u₀ with hA
  set B := a + (b - a) * v₀ with hB
  have m1 : a + (b - a) * r₀ < A := by rw [hA]; nlinarith
  have m2 : A < B := by rw [hA, hB]; nlinarith
  have m3 : B < b := by rw [hB]; nlinarith
  have m0 : a ≤ a + (b - a) * r₀ := by nlinarith [hr₀.1]
  obtain ⟨u', hu1, hu2⟩ := exists_rat_btwn m1
  obtain ⟨r', hr1, hr2⟩ := exists_rat_btwn hu1
  obtain ⟨δ, hδ, hb'⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run X).continuousAt.preimage_mem_nhds
    (N17_2Far.isOpen_half.mem_nhds (hin v₀ ⟨(l1.trans l2).le, le_rfl⟩)))
  rw [Real.ball_eq_Ioo] at hb'
  obtain ⟨v', hv1, hv2⟩ := exists_rat_btwn (lt_min m3 (show B < B + δ by linarith))
  obtain ⟨i, hi⟩ := h r' u' v' (by linarith) hr2 (hu2.trans (m2.trans hv1)) (by linarith [min_le_left b (B + δ)]) (by
    rintro _ ⟨x, hx, rfl⟩
    rcases le_total x B with hxB | hxB
    · obtain ⟨y, hy, rfl⟩ : ∃ y, y ∈ Icc r₀ v₀ ∧ a + (b - a) * y = x :=
        ⟨(x - a) / (b - a), ⟨(le_div_iff₀ hd).2 (by nlinarith [hx.1]), (div_le_iff₀ hd).2 (by nlinarith)⟩, by field_simp; ring⟩
      exact hin y hy
    · exact hb' ⟨by linarith, by linarith [hx.2, min_le_right b (B + δ)]⟩)
  refine ⟨i, N63_1Fin.subarc_trans ?_ hi⟩
  have e : (X.part a b).part u v = X.part A B := by
    rw [← eu, ← ev, N47_2Fin.part_of l2.le cφ.cont.continuousOn (cφ.mono.monotoneOn _) fun t ht => cφ.run t ⟨hu₀.1.trans ht.1, ht.2.trans hv₀.2⟩]
    refine N1_2.ofFun_congr fun s _ => ?_
    show X.run _ = X.run _
    congr 1
    rw [hA, hB]; ring
  have hv1' : (v' : ℝ) ≤ 1 := by linarith [min_le_left b (B + δ)]
  have hu0 : (0 : ℝ) ≤ u' := by linarith
  rw [e]
  refine N60_1Fin.subarc_map (part_sub X hu0 (hu2.trans (m2.trans hv1)) hv1' hu2.le m2.le hv1.le) (hΨ.mono ?_)
  rw [N15_1.trace_part X hu0 (hu2.trans (m2.trans hv1)).le hv1']
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total x B with hxB | hxB
  · obtain ⟨y, hy, rfl⟩ : ∃ y, y ∈ Icc r₀ v₀ ∧ a + (b - a) * y = x :=
      ⟨(x - a) / (b - a), ⟨(le_div_iff₀ hd).2 (by nlinarith [hx.1]), (div_le_iff₀ hd).2 (by nlinarith)⟩, by field_simp; ring⟩
    exact hin y hy
  · exact hb' ⟨by linarith, by linarith [hx.2, min_le_right b (B + δ)]⟩

/-! ### The codes of rays -/

theorem param_pos {β : ℝ → ℂ} {z : ℂ} {T x : ℝ} (hx : 0 < x) : prefixParam β z T x = β (T + Real.log x) := by
  simp only [prefixParam]; rw [ite_eq_right (not_le.2 hx)]

theorem param_exp {β : ℝ → ℂ} {z : ℂ} {T t : ℝ} : prefixParam β z T (Real.exp (t - T)) = β t := by
  rw [param_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring

/-- **A common arc of two paths gives a piece of the codes.** -/
theorem crv_sub {β : ℝ → ℂ} {z : ℂ} {T : ℝ} (t : Trk β z T) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    ∃ a b : ℝ, a < b ∧ b ≤ T ∧ ∀ {β' : ℝ → ℂ} {z' : ℂ} {T' : ℝ} (t' : Trk β' z' T') (σ : ℝ → ℝ), Fol β β' a b σ → σ b ≤ T' →
      (t.crv.part u v).subarc t'.crv := by
  obtain ⟨χ, cχ⟩ := N47_3Fin.trk_clk t
  obtain ⟨A, hA, eA⟩ := cχ.surj (y := u) ⟨hu.le, huv.le.trans hv⟩
  obtain ⟨B, hB, eB⟩ := cχ.surj (y := v) ⟨(hu.trans huv).le, hv⟩
  have hAB : A < B := not_le.1 fun h => huv.not_ge (eA ▸ eB ▸ cχ.mono h)
  have hA0 : 0 < A := hA.1.lt_of_ne fun h => hu.ne' (by rw [← eA, ← h, cχ.zero])
  refine ⟨T + Real.log A, T + Real.log B, by linarith [Real.log_lt_log hA0 hAB], by linarith [Real.log_nonpos hB.1 hB.2], ?_⟩
  intro β' z' T' t' σ hσ hσT
  obtain ⟨χ', cχ'⟩ := N47_3Fin.trk_clk t'
  have hl : ∀ s ∈ 𝕀, A ≤ A + (B - A) * s ∧ A + (B - A) * s ≤ B := fun s hs => lin_mem hAB.le hs
  have hm : ∀ s ∈ 𝕀, T + Real.log (A + (B - A) * s) ∈ Icc (T + Real.log A) (T + Real.log B) := fun s hs =>
    ⟨by linarith [Real.log_le_log hA0 (hl s hs).1], by linarith [Real.log_le_log (hA0.trans_le (hl s hs).1) (hl s hs).2]⟩
  have hm' : ∀ s ∈ 𝕀, Real.exp (σ (T + Real.log (A + (B - A) * s)) - T') ∈ 𝕀 := fun s hs =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [(hσ.maps (hm s hs)).2])⟩
  rw [← eA, ← eB, N47_2Fin.part_of hAB.le cχ.cont.continuousOn (cχ.mono.monotoneOn _) fun x hx => cχ.run x ⟨hA.1.trans hx.1, hx.2.trans hB.2⟩]
  refine N60_1Fin.subarc_of_clock (τ := fun s => χ' (Real.exp (σ (T + Real.log (A + (B - A) * s)) - T'))) (fun s hs => cχ'.mem (hm' s hs)) ?_ ?_ fun s hs => ?_
  · refine cχ'.cont.comp_continuousOn (Real.continuous_exp.comp_continuousOn ((hσ.cont.comp ?_ hm).sub continuousOn_const))
    refine continuousOn_const.add (ContinuousOn.log (by fun_prop) fun s hs => (hA0.trans_le (hl s hs).1).ne')
  · intro s hs s' hs' hss
    refine cχ'.mono (Real.exp_le_exp.2 (sub_le_sub_right (hσ.mono.monotoneOn (hm s hs) (hm s' hs') ?_) _))
    have : A + (B - A) * s ≤ A + (B - A) * s' := by nlinarith
    linarith [Real.log_le_log (hA0.trans_le (hl s hs).1) this]
  · rw [cχ'.run _ (hm' s hs), param_exp, hσ.pos _ (hm s hs), param_pos (hA0.trans_le (hl s hs).1)]

variable {k θ : ℝ} {b : Steps} {v : ℂ} {h : HField}

theorem lv_down {t s : ℝ} (ht : t ∈ Lv k θ b v h) (hs : s ≤ t) : s ∈ Lv k θ b v h := by
  obtain ⟨n, hn⟩ := ht; exact ⟨n, hs.trans hn⟩

/-- A ray which lands leaves each compact subset of the half-plane. -/
theorem good_stay (hv : v ∈ H) (hG : N64_3Fin.Good k θ b v h) {L : Set ℂ} (hL : IsCompact L) (hLH : L ⊆ H) :
    ∃ M ∈ Lv k θ b v h, ∀ t ∈ Lv k θ b v h, M < t → Xr k θ b v h t ∉ L := by
  obtain ⟨q, t⟩ := hG.tr hv
  have hC : IsClosed (pt '' L) := (hL.image OnePoint.continuous_coe).isClosed
  have hq : q ∉ pt '' L := fun hq => by
    have h1 := t.fr
    rw [N17_2Far.isOpen_half.frontier_eq] at h1
    exact h1.2 (image_mono hLH hq)
  obtain ⟨a, ha, h2⟩ := (N43_2Fin.mem_late t.path.ne).1 (t.lim (hC.isOpen_compl.mem_nhds hq))
  exact ⟨a, ha, fun r hr har hin => h2 ⟨hr, har⟩ ⟨_, hin, rfl⟩⟩

/-- **A ray whose germs are germs of the rays of a list is covered by the codes of the list.** -/
theorem ray_cvd {q : ℕ → ℂ} {ι : Type} {R : ι → Curve} (hq : ∀ n, q n ∈ H) (hG : N64_3Fin.Good k θ b v h)
    (hGq : ∀ n, N64_3Fin.Good k θ b (q n) h)
    (keep : ∀ i j, ∀ a ∈ Lv k θ b (q i) h, ∀ a' ∈ Lv k θ b (q j) h, Xr k θ b (q i) h a = Xr k θ b (q j) h a' →
      Co (neg (Xr k θ b (q i) h)) (neg (Xr k θ b (q j) h)) (-a) (-a') → Co (Xr k θ b (q i) h) (Xr k θ b (q j) h) a a')
    (short : ∀ τ ∈ Lv k θ b v h, ∃ n, ∃ τ' ∈ Lv k θ b (q n) h, Germ (Xr k θ b v h) (Xr k θ b (q n) h) τ τ')
    (hR : ∀ n, ∀ c ∈ Lv k θ b (q n) h, ∃ p, ∃ T' ≥ c, ∃ t' : Trk (Xr k θ b (q n) h) (q n) T', R p = t'.crv)
    {T : ℝ} (hT : T ∈ Lv k θ b v h) (t : Trk (Xr k θ b v h) v T) : Cvd t.crv id R := by
  intro r u w h1 h2 h3 h4 _
  rw [N7_4Fin.map_ident]
  obtain ⟨a, c, hac, hcT, hsub⟩ := crv_sub t (h1.trans h2) h3 h4.le
  have hc : c ∈ Lv k θ b v h := lv_down hT hcT
  have hP := N43_2Fin.path_of_fine hG.1.1
  have hct : ContinuousOn (Xr k θ b v h) (Icc a c) := t.cont.mono fun x hx => hx.2.trans hcT
  obtain ⟨n, σ, hσ, hσc⟩ := N65_3Fin.stitch (Y := fun n => Xr k θ b (q n) h) (A := fun n => Lv k θ b (q n) h) (fun n x hx y hy => lv_down hx hy)
    (fun n => (N43_2Fin.path_of_fine (hGq n).1.1).op) (fun n => N43_2Fin.locArc_of_fine (hGq n).1.1) keep hac hct
    (fun n => good_stay (hq n) (hGq n) (isCompact_Icc.image_of_continuousOn hct)
      (by rintro _ ⟨x, hx, rfl⟩; exact hP.maps (lv_down hc hx.2))) fun x hx => short x (lv_down hc hx.2.le)
  obtain ⟨p, T', hT', t', e⟩ := hR n _ hσc
  exact ⟨p, e ▸ hsub t' σ hσ hT'⟩

/-- **From the coverage in a chart to the germs.** -/
theorem cvd_ray {z : ℕ → ℂ} {γ : ℕ → Ray} {Ψ : SphereMap} {ι : Type} {R : ι → Curve} (hz : ∀ i, z i ∈ H)
    (hf : N28_2Fin.Fine (around hWin v) (halfRay k θ b v h)) (hfz : ∀ i, N28_2Fin.Fine (around hWin (z i)) (γ i))
    (hR : ∀ p, ∃ i m, (R p).Prefix (Ray.geometry hWin (z i) (γ i) m)) {T : ℝ} (hT : T ∈ Lv k θ b v h) (t : Trk (Xr k θ b v h) v T)
    (hcov : Cvd t.crv Ψ R) (hΨ : ContinuousOn Ψ half) (hi : InjOn Ψ half) (hm : MapsTo Ψ half half) {τ : ℝ} (hτ : τ < T) :
    ∃ i, ∃ τ' ∈ N25_6Fin.Alive (around hWin (z i)) (γ i), Germ (fun r => localCoord Ψ (Xr k θ b v h r)) (N43_1Fin.pos hWin (z i) (γ i)) τ τ' := by
  set X := Xr k θ b v h with hX
  have hP := N43_2Fin.path_of_fine hf
  obtain ⟨d₀, hd₀, -, hinj₀⟩ := N43_2Fin.locArc_of_fine hf τ (lv_down hT hτ.le)
  set d := min d₀ (T - τ)
  have hd : 0 < d := lt_min hd₀ (by linarith)
  have hinj : InjOn X (Icc (τ - d) (τ + d)) := hinj₀.mono (Icc_subset_Icc (by linarith [min_le_left d₀ (T - τ)]) (by linarith [min_le_left d₀ (T - τ)]))
  have hdT : τ + d ≤ T := by linarith [min_le_right d₀ (T - τ)]
  obtain ⟨χ, cχ⟩ := N47_3Fin.trk_clk t
  set A := Real.exp (τ - d - T) with hA
  set B := Real.exp (τ + d - T) with hB
  have hA0 : 0 < A := Real.exp_pos _
  have hAB : A < B := Real.exp_lt_exp.2 (by linarith)
  have hB1 : B ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hBA : 0 < B - A := by linarith
  -- the time of the ray
  let ℓ : ℝ → ℝ := fun s => T + Real.log (A + (B - A) * s)
  have hl : ∀ s ∈ 𝕀, A ≤ A + (B - A) * s ∧ A + (B - A) * s ≤ B := fun s hs => lin_mem hAB.le hs
  have hℓ : ∀ s ∈ 𝕀, ℓ s ∈ Icc (τ - d) (τ + d) := fun s hs => by
    have e1 : Real.log A = τ - d - T := Real.log_exp _
    have e2 : Real.log B = τ + d - T := Real.log_exp _
    exact ⟨by show _ ≤ T + _; linarith [Real.log_le_log hA0 (hl s hs).1],
      by show T + _ ≤ _; linarith [Real.log_le_log (hA0.trans_le (hl s hs).1) (hl s hs).2]⟩
  have hℓi : InjOn ℓ 𝕀 := fun x hx y hy e => by
    have e1 : Real.log (A + (B - A) * x) = Real.log (A + (B - A) * y) := add_left_cancel e
    have e2 := Real.log_injOn_pos (hA0.trans_le (hl x hx).1) (hA0.trans_le (hl y hy).1) e1
    exact mul_left_cancel₀ hBA.ne' (by linarith)
  have hAI : A ∈ 𝕀 := ⟨hA0.le, hAB.le.trans hB1⟩
  have hBI : B ∈ 𝕀 := ⟨hA0.le.trans hAB.le, hB1⟩
  have hχAB : χ A < χ B := (cχ.mono hAB.le).lt_of_ne fun e => by
    have e1 := cχ.run A hAI
    rw [e, cχ.run B hBI, hA, hB, param_exp, param_exp] at e1
    have := hinj ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ (OnePoint.coe_injective e1)
    linarith
  set Y := t.crv.part (χ A) (χ B) with hY
  set F : ℝ → Sph := fun s => pt (X (ℓ s)) with hF
  have eY : Y = Curve.ofFun F := by
    rw [hY, N47_2Fin.part_of hAB.le cχ.cont.continuousOn (cχ.mono.monotoneOn _) fun x hx => cχ.run x ⟨hA0.le.trans hx.1, hx.2.trans hB1⟩]
    refine N1_2.ofFun_congr fun s hs => ?_
    show pt _ = pt _
    rw [param_pos (hA0.trans_le (hl s hs).1)]
  have hFc : ContinuousOn F 𝕀 := OnePoint.continuous_coe.comp_continuousOn ((t.cont.mono fun x hx => (show x ≤ T from hx.2.trans hdT)).comp
    (continuousOn_const.add (ContinuousOn.log (by fun_prop) fun s hs => (hA0.trans_le (hl s hs).1).ne')) hℓ)
  have hFi : InjOn F 𝕀 := fun x hx y hy e => hℓi hx hy (hinj (hℓ x hx) (hℓ y hy) (OnePoint.coe_injective e))
  obtain ⟨φ, cφ⟩ := clock_all hFc
  rw [← eY] at cφ
  have hφs := cφ.strict hFi
  have hin : ∀ x ∈ Ioo (0 : ℝ) 1, Y.run x ∈ half := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := cφ.surj (Ioo_subset_Icc_self hx)
    rw [cφ.run s hs]
    exact ⟨_, hP.maps (lv_down hT ((hℓ s hs).2.trans hdT)), rfl⟩
  -- the place of the time `r`
  let ρ : ℝ → ℝ := fun r => (Real.exp (r - T) - A) / (B - A)
  have hρm : StrictMono ρ := fun x y hxy => div_lt_div_of_pos_right (by linarith [Real.exp_lt_exp.2 (show x - T < y - T by linarith)]) hBA
  have hρA : ρ (τ - d) = 0 := by show (A - A) / _ = 0; rw [sub_self, zero_div]
  have hρB : ρ (τ + d) = 1 := div_self hBA.ne'
  have hρ : ∀ r ∈ Icc (τ - d) (τ + d), ρ r ∈ 𝕀 := fun r hr => ⟨hρA ▸ hρm.monotone hr.1, hρB ▸ hρm.monotone hr.2⟩
  have hℓρ : ∀ r, ℓ (ρ r) = r := fun r => by
    show T + Real.log (A + (B - A) * ((Real.exp (r - T) - A) / (B - A))) = r
    rw [mul_div_cancel₀ _ hBA.ne', add_sub_cancel, Real.log_exp]; ring
  have hτI : τ ∈ Ioo (τ - d) (τ + d) := ⟨by linarith, by linarith⟩
  have hρτ : ρ τ ∈ Ioo (0 : ℝ) 1 := ⟨hρA ▸ hρm hτI.1, hρB ▸ hρm hτI.2⟩
  have hτI' := Ioo_subset_Icc_self hρτ
  have hφτ : φ (ρ τ) ∈ Ioo (0 : ℝ) 1 := ⟨by have := hφs mem0 hτI' hρτ.1; rwa [cφ.zero] at this, by have := hφs hτI' mem1 hρτ.2; rwa [cφ.one] at this⟩
  obtain ⟨i, τ', hτ', hg⟩ := N65_3Fin.cvd_germ (cvd_part hcov (cχ.mem hAI).1 hχAB (cχ.mem hBI).2 hΨ) (cφ.simple hFi) hz hfz hR le_rfl le_rfl hφτ hin hΨ hi hm
  refine ⟨i, τ', hτ', N65_3Fin.germ_comp (χ := fun r => φ (ρ r)) hτI ?_ (fun x hx y hy hxy => hφs (hρ x hx) (hρ y hy) (hρm hxy)) (fun r hr => ?_) hg⟩
  · refine (cφ.cont.comp ?_).continuousOn
    exact ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).sub continuous_const).div_const _
  · show value (Ψ (Y.run (φ (ρ r)))) = value (Ψ (pt (X r)))
    rw [cφ.run _ (hρ r hr)]
    show value (Ψ (pt (X (ℓ (ρ r))))) = _
    rw [hℓρ]

end IGBlueprint.Lib.N65_4Fin
