import IGBlueprint.Lib.N72_6FinCarInv
import IGBlueprint.Lib.N66_1FinRArm
import IGBlueprint.Lib.N57_2FinScn

/-!
# Node 72.6, `CarryStep`: no extra turn between the walk and the bank

`Trk`: the piece of the curve `R` on `[q, w]` goes by the chart `f` to the curve `B`, with the clock `κ`. `Wd m v`: near the time `v` the secants of `R` are those of `B`
turned by a local inverse of `f`, with `m` full turns. The number `m` is determined (`Wd.uniq`), constant, and zero at a calibrated time: `all_zero`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_6Fin.Car

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N66_1Fin (cp reoff carries_ex)
open IGBlueprint.Lib.N57_2Fin (Arc0)

variable {f : SphereMap} {a : ℂ → ℝ} {R B : Curve} {α β : ℝ → ℝ → ℝ} {q w k o₀ v : ℝ} {κ : ℝ → ℝ} {m m' : ℤ}

/-- The curve in the plane. -/
abbrev pl (B : Curve) (t : ℝ) : ℂ := value (B.run t)

/-- **The piece of `R` on `[q, w]` goes to `B`.** -/
structure Trk (f : SphereMap) (a : ℂ → ℝ) (R B : Curve) (α β : ℝ → ℝ → ℝ) (q w : ℝ) (κ : ℝ → ℝ) : Prop where
  q0 : 0 ≤ q
  lt : q < w
  w1 : w ≤ 1
  inj : InjOn (localCoord f) H
  arc : Arc0 B
  cont : ContinuousOn κ (Icc q w)
  mono : StrictMonoOn κ (Icc q w)
  mem : MapsTo κ (Icc q w) (Ioo 0 1)
  secR : liftedSecants (Ico 0 1) (pl R) β
  secB : liftedSecants (Ico 0 1) (pl B) α
  loc : ∀ v ∈ Ioo q w, ∃ V ψ T b, Inv f a V ψ T b ∧ pl B (κ v) ∈ V ∧ ∀ᶠ o in 𝓝 v, pl B (κ o) ∈ V ∧ ψ (pl B (κ o)) = pl R o

theorem arc_cont (h : Arc0 B) : ContinuousOn (pl B) (Ico 0 1) := fun t ht =>
  ((N59_2Fin.continuousAt_value' (h.fin t ht)).comp (N17_2Window.continuous_run B).continuousAt).continuousWithinAt

theorem arc_inj (h : Arc0 B) : InjOn (pl B) (Ico 0 1) := fun t ht t' ht' e => by
  refine h.simple ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩ ?_
  rw [← N57_2Fin.pt_value (h.fin t ht), ← N57_2Fin.pt_value (h.fin t' ht')]
  exact congrArg pt e

theorem arc_cl (h : Arc0 B) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : pl B t ∈ closure H := by
  refine N47_2FinLaw.cl_iff.2 (N47_2Fin.mem_chalf.1 ?_)
  rw [N57_2Fin.pt_value (h.fin t ht)]
  exact h.half ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

/-- **Near `v` the turn has `m` more full turns.** -/
def Wd (k o₀ : ℝ) (f : SphereMap) (a : ℂ → ℝ) (R B : Curve) (α β : ℝ → ℝ → ℝ) (q w : ℝ) (κ : ℝ → ℝ) (m : ℤ) (v : ℝ) : Prop :=
  ∃ V ψ T b, Inv f a V ψ T b ∧ ∃ I ∈ 𝓝 v, I ⊆ Ioo q w ∧ Carries k 0 V ψ T (reoff (cp R β) o₀) (reoff (cp B α) (o₀ + m * (2 * π * chi k))) I κ

theorem Trk.exists_wd (h : Trk f a R B α β q w κ) (k o₀ : ℝ) (hv : v ∈ Ioo q w) : ∃ m, Wd k o₀ f a R B α β q w κ m v := by
  obtain ⟨V, ψ, T, b, N, -, h2⟩ := h.loc v hv
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and (Ioo_mem_nhds hv.1 hv.2))
  have hsub : ball v δ ⊆ Ioo q w := fun o ho => (h3 o ho).2
  have hs' : ball v δ ⊆ Icc q w := hsub.trans Ioo_subset_Icc_self
  have h01 : ball v δ ⊆ Ioo 0 1 := fun o ho => ⟨h.q0.trans_lt (hsub ho).1, (hsub ho).2.trans_le h.w1⟩
  have ms : ∀ {S S' : Set ℝ} {g : ℝ → ℂ} {c : ℝ → ℝ → ℝ}, S ⊆ S' → liftedSecants S' g c → liftedSecants S g c := fun hAB hs =>
    ⟨hs.1.mono fun q hq => ⟨hAB hq.1, hAB hq.2.1, hq.2.2⟩, fun q hq => hs.2 q ⟨hAB hq.1, hAB hq.2.1, hq.2.2⟩⟩
  have hm : MapsTo κ (ball v δ) (Ioo 0 1) := h.mem.mono_left hs'
  obtain ⟨m, C⟩ := carries_ex (k := k) N.pair (a := reoff (cp R β) o₀) (p := cp B α) (I := ball v δ) (J := Ioo 0 1) (convex_ball _ _) h01 (κ := κ)
    hm hm (h.mono.mono hs') (h.cont.mono hs') (fun o ho => (h3 o ho).1) ((arc_cont h.arc).mono Ioo_subset_Ico_self) ((arc_inj h.arc).mono Ioo_subset_Ico_self)
    (ms (h01.trans Ioo_subset_Ico_self) h.secR) (ms Ioo_subset_Ico_self h.secB)
  exact ⟨m, V, ψ, T, b, N, _, ball_mem_nhds v hδ, hsub, C⟩

theorem Wd.near (h : Wd k o₀ f a R B α β q w κ m v) : ∀ᶠ o in 𝓝 v, Wd k o₀ f a R B α β q w κ m o := by
  obtain ⟨V, ψ, T, b, N, I, hI, h1, C⟩ := h
  filter_upwards [eventually_mem_nhds_iff.2 hI] with o ho using ⟨V, ψ, T, b, N, I, ho, h1, C⟩

/-- **The difference of the secants near `v`.** -/
theorem Wd.lim (h : Wd k o₀ f a R B α β q w κ m v) (hk : 0 < chi k) (hB : Arc0 B) (hκ : MapsTo κ (Icc q w) (Ioo 0 1)) :
    ∃ V ψ T b, Inv f a V ψ T b ∧ pl B (κ v) ∈ V ∧ ψ (pl B (κ v)) = pl R v ∧
      ∀ ε > 0, ∃ δ > 0, ∀ o ∈ Ioo (v - δ) (v + δ), ∀ o' ∈ Ioo o (v + δ), κ o < κ o' ∧ |α (κ o) (κ o') - β o o' + b (pl B (κ v)) + m * (2 * π)| < ε := by
  obtain ⟨V, ψ, T, b, N, I, hI, h1, C⟩ := h
  obtain ⟨h2, h3⟩ := C.pos v (mem_of_mem_nhds hI)
  refine ⟨V, ψ, T, b, N, h2, h3, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h4⟩ := joint N.op N.diff N.inj N.pair N.diag h2 hε
  have hmem : ∀ o ∈ I, κ o ∈ Ioo (0 : ℝ) 1 := fun o ho => hκ (Ioo_subset_Icc_self (h1 ho))
  have hc : ContinuousAt (fun o => pl B (κ o)) v :=
    (((arc_cont hB).mono Ioo_subset_Ico_self).comp C.cont hmem).continuousAt hI
  obtain ⟨d, hd, h5⟩ := Metric.eventually_nhds_iff_ball.1 ((hc.eventually (ball_mem_nhds _ hδ)).and hI)
  rw [Real.ball_eq_Ioo] at h5
  refine ⟨d, hd, fun o ho o' ho' => ?_⟩
  obtain ⟨a1, a2⟩ := h5 o ho
  obtain ⟨b1, b2⟩ := h5 o' ⟨ho.1.trans ho'.1, ho'.2⟩
  have hlt := C.mono a2 b2 ho'.1
  refine ⟨hlt, ?_⟩
  have h6 : o₀ + 0 + chi k * β o o' = o₀ + m * (2 * π * chi k) + chi k * (α (κ o) (κ o') + T (pl B (κ o)) (pl B (κ o'))) := C.arg o a2 o' b2 ho'.1
  have h7 : β o o' = m * (2 * π) + (α (κ o) (κ o') + T (pl B (κ o)) (pl B (κ o'))) := by
    refine mul_left_cancel₀ hk.ne' ?_
    linear_combination h6
  have h8 := h4 _ a1 _ b1 fun e => hlt.ne (arc_inj hB (Ioo_subset_Ico_self (hmem o a2)) (Ioo_subset_Ico_self (hmem o' b2)) e)
  rw [h7, show α (κ o) (κ o') - (m * (2 * π) + (α (κ o) (κ o') + T (pl B (κ o)) (pl B (κ o')))) + b (pl B (κ v)) + m * (2 * π) =
    -(T (pl B (κ o)) (pl B (κ o')) - b (pl B (κ v))) by ring, abs_neg]
  exact h8

/-- Two local inverses have the same turn. -/
theorem Inv.same (hi : InjOn (localCoord f) H) {V V' : Set ℂ} {ψ ψ' : ℂ → ℂ} {T T' : ℂ → ℂ → ℝ} {b b' : ℂ → ℝ} (N : Inv f a V ψ T b) (N' : Inv f a V' ψ' T' b')
    {z : ℂ} (hz : z ∈ V) (hz' : z ∈ V') (hc : z ∈ closure H) : b z = b' z := by
  have : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hc
  have h1 := ((N.bc.continuousAt (N.op.mem_nhds hz)).tendsto).mono_left (nhdsWithin_le_nhds (s := H))
  have h2 := ((N'.bc.continuousAt (N'.op.mem_nhds hz')).tendsto).mono_left (nhdsWithin_le_nhds (s := H))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (N.op.mem_nhds hz), nhdsWithin_le_nhds (N'.op.mem_nhds hz')] with y h3 h4 h5
  obtain ⟨a1, a2, a3⟩ := N.up y h4 h3
  obtain ⟨b1, b2, b3⟩ := N'.up y h5 h3
  rw [a3, b3, hi a1 b1 (a2.trans b2.symm)]

theorem int_zero {n : ℤ} (h : |(n : ℝ) * (2 * π)| < 4) : n = 0 := by
  by_contra hn
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h
  nlinarith [Real.pi_gt_three]

theorem Trk.uniq (h : Trk f a R B α β q w κ) (hk : 0 < chi k) (hv : v ∈ Ioo q w) (h1 : Wd k o₀ f a R B α β q w κ m v)
    (h2 : Wd k o₀ f a R B α β q w κ m' v) : m = m' := by
  obtain ⟨V, ψ, T, b, N, n1, -, n2⟩ := h1.lim hk h.arc h.mem
  obtain ⟨V', ψ', T', b', N', n1', -, n2'⟩ := h2.lim hk h.arc h.mem
  have e := N.same h.inj N' n1 n1' (arc_cl h.arc (Ioo_subset_Ico_self (h.mem (Ioo_subset_Icc_self hv))))
  obtain ⟨δ, hδ, k1⟩ := n2 1 one_pos
  obtain ⟨δ', hδ', k2⟩ := n2' 1 one_pos
  have hd : 0 < min δ δ' := lt_min hδ hδ'
  have l1 := min_le_left δ δ'; have l2 := min_le_right δ δ'
  have a1 := (k1 v ⟨by linarith, by linarith⟩ (v + min δ δ' / 2) ⟨by linarith, by linarith⟩).2
  have a2 := (k2 v ⟨by linarith, by linarith⟩ (v + min δ δ' / 2) ⟨by linarith, by linarith⟩).2
  rw [e] at a1
  have : m - m' = 0 := int_zero (by
    push_cast
    rw [abs_lt] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
  omega

/-- **No turn at a calibrated time.** -/
theorem Trk.cal (h : Trk f a R B α β q w κ) (hk : 0 < chi k) (hv : v ∈ Ioo q w) (h1 : Wd k o₀ f a R B α β q w κ m v)
    (hrun : ∀ o ∈ Icc q w, f (R.run o) = B.run (κ o)) {t : ℝ} (ht : κ v = t) {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ s ∈ Ioo (t-δ) (t+δ), ∀ s' ∈ Ioo s (t+δ), ∀ o ∈ Ioo (v-δ) (v+δ), ∀ o' ∈ Ioo o (v+δ), f (R.run o) = B.run s → f (R.run o') = B.run s' →
      ∀ z ∈ H, ‖z-value (R.run v)‖ < δ → |α s s'-β o o'-a z| < 1) : m = 0 := by
  obtain ⟨V, ψ, T, b, N, n1, n0, n2⟩ := h1.lim hk h.arc h.mem
  obtain ⟨δ', hδ', k1⟩ := n2 1 one_pos
  have hκ : ContinuousAt κ v := (h.cont.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hv.1 hv.2)
  obtain ⟨d, hd, k2⟩ := Metric.eventually_nhds_iff_ball.1 ((hκ.eventually (by rw [ht]; exact Ioo_mem_nhds (show t - δ < t by linarith) (show t < t + δ by linarith))).and
    (Icc_mem_nhds hv.1 hv.2))
  rw [Real.ball_eq_Ioo] at k2
  -- a time after `v`
  set e := min d (min δ δ') / 2 with he
  have he0 : 0 < e := half_pos (lt_min hd (lt_min hδ hδ'))
  have l1 : e < d := by have := min_le_left d (min δ δ'); have : 0 < min d (min δ δ') := lt_min hd (lt_min hδ hδ'); linarith
  have l2 : e < δ := by have := (min_le_right d (min δ δ')).trans (min_le_left _ _); have : 0 < min d (min δ δ') := lt_min hd (lt_min hδ hδ'); linarith
  have l3 : e < δ' := by have := (min_le_right d (min δ δ')).trans (min_le_right _ _); have : 0 < min d (min δ δ') := lt_min hd (lt_min hδ hδ'); linarith
  obtain ⟨a1, a2⟩ := k1 v ⟨by linarith, by linarith⟩ (v + e) ⟨by linarith, by linarith⟩
  obtain ⟨b1, b2⟩ := k2 v ⟨by linarith, by linarith⟩
  obtain ⟨c1, c2⟩ := k2 (v + e) ⟨by linarith, by linarith⟩
  -- a point of the half-plane near the image
  have hcl := arc_cl h.arc (Ioo_subset_Ico_self (h.mem (Ioo_subset_Icc_self hv)))
  have : (𝓝[H] (pl B (κ v))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hψ : ContinuousAt ψ (pl B (κ v)) := (N.diff.differentiableAt (N.op.mem_nhds n1)).continuousAt
  have e1 : ∀ᶠ y in 𝓝[H] (pl B (κ v)), ψ y ∈ ball (ψ (pl B (κ v))) δ := (hψ.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hδ)
  have e2 : ∀ᶠ y in 𝓝[H] (pl B (κ v)), b y ∈ ball (b (pl B (κ v))) 1 :=
    ((N.bc.continuousAt (N.op.mem_nhds n1)).tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ one_pos)
  have e3 : ∀ᶠ y in 𝓝[H] (pl B (κ v)), y ∈ V := nhdsWithin_le_nhds (N.op.mem_nhds n1)
  obtain ⟨y, ⟨⟨y1, y2⟩, y3⟩, y4⟩ := (((e1.and e2).and self_mem_nhdsWithin).and e3).exists
  obtain ⟨z1, -, z3⟩ := N.up y y4 y3
  have h9 := hc (κ v) b1 (κ (v + e)) ⟨a1, c1.2⟩ v ⟨by linarith, by linarith⟩ (v + e) ⟨by linarith, by linarith⟩ (hrun _ b2) (hrun _ c2) (ψ y) z1
    (by rw [n0, mem_ball, dist_eq_norm] at y1; exact y1)
  rw [mem_ball, Real.dist_eq] at y2
  refine int_zero ?_
  rw [abs_lt] at a2 h9 y2 ⊢
  constructor <;> linarith [a2.1, a2.2, h9.1, h9.2, y2.1, y2.2]

/-- **No extra turn anywhere.** -/
theorem Trk.all_zero (h : Trk f a R B α β q w κ) (hk : 0 < chi k) {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo q w) (h0 : ∀ m, Wd k o₀ f a R B α β q w κ m v₀ → m = 0) :
    ∀ v ∈ Ioo q w, Wd k o₀ f a R B α β q w κ 0 v := by
  choose! N hN using fun v (hv : v ∈ Ioo q w) => h.exists_wd k o₀ hv
  have hc : ContinuousOn N (Ioo q w) := fun t ht => by
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => N t) continuousWithinAt_const ?_ rfl
    filter_upwards [nhdsWithin_le_nhds (hN t ht).near, self_mem_nhdsWithin] with r hr hrI
    exact h.uniq hk hrI (hN r hrI) hr
  intro v hv
  have := isPreconnected_Ioo.constant hc hv hv₀
  rw [← h0 _ (hN v₀ hv₀), ← this]; exact hN v hv

end IGBlueprint.Lib.N72_6Fin.Car
