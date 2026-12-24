import IGBlueprint.Lib.N11_4SdjWal
import IGBlueprint.Lib.N5_3GeneralPaste

/-!
# Node 11.4: a thin zigzag beside a chord

`Zig F t₁ t₂ Γ ρ`: paths `Γ h`, `0 < h ≤ 1`, simple, equal to `F` off `(t₁, t₂)` and in the half-plane there, which converge for `h → 0` to
the path `F ∘ ρ`, which goes back along `F`. `exists_zig`: a chord has such paths at every time (read in the chart of a side pocket).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_not_half realPt_zero)

local notation "I" => unitInterval

/-! ### The zigzag in the plane -/

/-- The first coordinate: from `0` to `1`, not monotone. -/
def zp (z : ℝ) : ℝ := z * (8 * z ^ 2 - 12 * z + 5)

theorem zp_lt {z : ℝ} (h : z < 1) : zp z < 1 := by
  have h1 : 1 - zp z = (1 - z) * (8 * z ^ 2 - 4 * z + 1) := by unfold zp; ring
  have h2 : 0 < 8 * z ^ 2 - 4 * z + 1 := by nlinarith [sq_nonneg (4 * z - 1)]
  have := mul_pos (sub_pos.2 h) h2
  linarith

theorem zp_nonneg {z : ℝ} (h : 0 ≤ z) : 0 ≤ zp z := mul_nonneg h (by nlinarith [sq_nonneg (4 * z - 3)])

def zx (σ : ℝ) : ℝ := zp (min (4 / 3 * σ) 1)
def zy (σ : ℝ) : ℝ := min (4 * σ) (12 * (1 - σ))

theorem zx_cont : Continuous zx := by unfold zx zp; fun_prop
theorem zy_cont : Continuous zy := by unfold zy; fun_prop

theorem zx_mem {σ : ℝ} (h : σ ∈ I) : zx σ ∈ I := by
  refine ⟨zp_nonneg (le_min (by linarith [h.1]) zero_le_one), ?_⟩
  rcases (min_le_right (4 / 3 * σ) 1).lt_or_eq with h1 | h1
  · exact (zp_lt h1).le
  · unfold zx; rw [h1]; norm_num [zp]

theorem zy_pos {σ : ℝ} (h : σ ∈ Ioo (0 : ℝ) 1) : 0 < zy σ := lt_min (by linarith [h.1]) (by linarith [h.2])
theorem zy_nonneg {σ : ℝ} (h : σ ∈ I) : 0 ≤ zy σ := le_min (by linarith [h.1]) (by linarith [h.2])

theorem zxy_inj {σ σ' : ℝ} (hx : zx σ = zx σ') (hy : zy σ = zy σ') : σ = σ' := by
  have low : ∀ s : ℝ, s ≤ 3 / 4 → zy s = 4 * s := fun s hs => min_eq_left (by linarith)
  have high : ∀ s : ℝ, 3 / 4 ≤ s → zy s = 12 * (1 - s) ∧ zx s = 1 := fun s hs =>
    ⟨min_eq_right (by linarith), by unfold zx; rw [min_eq_right (by linarith)]; norm_num [zp]⟩
  have lt : ∀ s : ℝ, s < 3 / 4 → zx s < 1 := fun s hs => zp_lt ((min_le_left _ _).trans_lt (by linarith))
  rcases lt_or_ge σ (3 / 4) with h | h <;> rcases lt_or_ge σ' (3 / 4) with h' | h'
  · rw [low _ h.le, low _ h'.le] at hy; linarith
  · exact absurd (hx.trans (high _ h').2) (lt _ h).ne
  · exact absurd (hx.symm.trans (high _ h).2) (lt _ h').ne
  · rw [(high _ h).1, (high _ h').1] at hy; linarith

/-! ### The zigzag beside a chord -/

structure Zig (F : ℝ → Sph) (t₁ t₂ : ℝ) (Γ : ℝ → ℝ → Sph) (ρ : ℝ → ℝ) : Prop where
  lt : t₁ < t₂
  cont : ContinuousOn (fun z : ℝ × ℝ => Γ z.1 z.2) (I ×ˢ I)
  inj : ∀ h ∈ Ioc (0 : ℝ) 1, InjOn (Γ h) I
  half : ∀ h ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Ioo t₁ t₂, Γ h u ∈ half
  off : ∀ h, ∀ u ∉ Ioo t₁ t₂, Γ h u = F u
  zero : ∀ u, Γ 0 u = F (ρ u)
  rc : ContinuousOn ρ I
  rm : ∀ u ∈ Icc t₁ t₂, ρ u ∈ Icc t₁ t₂
  ro : ∀ u ∉ Ioo t₁ t₂, ρ u = u
  back : ∃ a b, t₁ < a ∧ a < b ∧ b < t₂ ∧ ρ b < ρ a

/-- The inverse of a simple path is continuous. -/
theorem inv_cont {F : ℝ → Sph} (hF : ContinuousOn F I) (iF : InjOn F I) : ContinuousOn (Function.invFunOn F I) (F '' I) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨F '' (I ∩ t), ((isCompact_Icc.inter_right ht).image_of_continuousOn (hF.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, u, hu, rfl⟩
    exact ⟨⟨u, ⟨hu, by rwa [mem_preimage, iF.leftInvOn_invFunOn hu] at h1⟩, rfl⟩, u, hu, rfl⟩
  · rintro ⟨⟨u, ⟨hu, h1⟩, rfl⟩, -⟩
    exact ⟨by rwa [mem_preimage, iF.leftInvOn_invFunOn hu], u, hu, rfl⟩

/-- The chart of a pocket at a time of a chord. -/
theorem chart_at {c : Curve} (hs : c.Simple) (hh : halfChord c) {q : Sph} (hq : q ∈ c.trace) (h0 : q ≠ pt 0) (h1 : q ≠ pole) :
    ∃ (K : SphereMap) (s : Side) (x : ℝ), ContinuousOn K (closure half) ∧ InjOn K (closure half) ∧ (∀ p ∈ half, K p ∈ half ∧ K p ∉ c.trace) ∧
      x ∈ s.ray ∧ K (realPt x) = q ∧ ∀ y ∈ s.ray, K (realPt y) ∈ c.trace := by
  obtain ⟨t, ht, rfl⟩ := hq
  have hc := N11_3Fin.run_cont c
  obtain ⟨σ, hσ⟩ : ∃ σ : Side, t ∉ N5_3.sideContacts σ c := by
    by_contra hn
    push Not at hn
    have a := (hn .left).2
    have b := (hn .right).2
    rcases N5_3.shore_cases a with e | ⟨x, hx, e⟩
    · exact h1 e
    rcases N5_3.shore_cases b with e' | ⟨y, hy, e'⟩
    · exact h1 e'
    have e2 := N7_3Fin.realPt_inj (e.symm.trans e')
    simp only [Side.sign] at hx hy
    have : x = 0 := by linarith
    exact h0 (by rw [e, this, realPt_zero])
  obtain ⟨P, hP, hPs, hf, hl⟩ := N5_3.interval_exists ⟨hs, hh⟩ ht hσ
  have fI : P.first ∈ I := ⟨hP.1, by linarith [ht.2]⟩
  have lI : P.last ∈ I := ⟨by linarith [ht.1], hP.2.2.1⟩
  have harc : P.arc c = seg c.run P.first P.last := rfl
  have hE := seg_ends hc fI lI
  have hb := hP.2.2.2.2.2.2.2.1
  have hmem : c.run t ∈ (P.arc c).openTrace := by
    have h2 : c.run t ∈ (P.arc c).trace := by rw [harc]; exact (seg_mem hc fI lI hP.2.1.le).2 ⟨t, ⟨hf.le, hl.le⟩, rfl⟩
    rcases N9_3Fin.trace_split _ h2 with h | h | h
    · exact h
    · rw [harc, hE.1] at h; exact absurd (hs ht fI h) hf.ne'
    · rw [harc, hE.2] at h; exact absurd (hs ht lI h) hl.ne
  have hsub : (P.arc c).openTrace ⊆ c.trace := by
    rintro _ ⟨u, hu, rfl⟩
    have h2 : (P.arc c).run u ∈ (P.arc c).trace := ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
    rw [harc] at h2 ⊢
    obtain ⟨v, hv, e⟩ := (seg_mem hc fI lI hP.2.1.le).1 h2
    exact ⟨v, ⟨fI.1.trans hv.1, hv.2.trans lI.2⟩, e⟩
  rw [← hb] at hmem hsub
  obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hmem
  refine ⟨P.chart, P.side.opp, x, hP.2.2.2.2.1.1.1.2, hP.2.2.2.2.1.2, fun p hp => ?_, hx, e, fun y hy => hsub ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
  obtain ⟨z, hz, e'⟩ := hP.2.2.2.2.1.1.1.1.2.2.1.mapsTo hp
  obtain ⟨w, -, e2⟩ := hP.2.2.2.1
  rw [e2] at hz
  have h3 := connectedComponentIn_subset _ _ hz
  rw [← e']
  exact ⟨⟨z, h3.1, rfl⟩, h3.2⟩

/-- A small part of the chord in a chart, in the direction of the path. -/
theorem line_at {F : ℝ → Sph} (hF : ContinuousOn F I) (iF : InjOn F I) {K : SphereMap} (cK : ContinuousOn K (closure half)) (iK : InjOn K (closure half))
    {s : Side} {x t lo hi : ℝ} (hx : x ∈ s.ray) (ht : t ∈ Ioo lo hi) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (e : K (realPt x) = F t)
    (hK : ∀ y ∈ s.ray, K (realPt y) ∈ F '' I) :
    ∃ (u v : ℝ) (γ : ℝ → ℝ), u ≠ v ∧ ContinuousOn γ I ∧ StrictMonoOn γ I ∧ (∀ ξ ∈ I, γ ξ ∈ Ioo lo hi ∧ K (realPt (u + (v - u) * ξ)) = F (γ ξ)) := by
  set g : ℝ → ℝ := fun y => Function.invFunOn F I (K (realPt y)) with hg
  have hg' : ∀ y ∈ s.ray, g y ∈ I ∧ F (g y) = K (realPt y) := fun y hy =>
    ⟨Function.invFunOn_mem (hK y hy), Function.invFunOn_eq (hK y hy)⟩
  have hO : IsOpen s.ray := by
    show IsOpen {x : ℝ | 0 < s.sign * x}
    exact isOpen_lt continuous_const (by fun_prop)
  have cg : ContinuousOn g s.ray := (inv_cont hF iF).comp
    ((cK.comp_continuous N4_5ZE.continuous_realPt fun y => realPt_mem y).continuousOn) fun y hy => hK y hy
  have ig : InjOn g s.ray := fun a ha b hb h => N7_3Fin.realPt_inj (iK (realPt_mem a) (realPt_mem b) (by rw [← (hg' a ha).2, ← (hg' b hb).2, h]))
  have gx : g x = t := iF (hg' x hx).1 ⟨by linarith [ht.1], by linarith [ht.2]⟩ ((hg' x hx).2.trans e)
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ s.ray ∧ g y ∈ Ioo lo hi :=
    Filter.Eventually.and (show ∀ᶠ y in 𝓝 x, y ∈ s.ray from hO.mem_nhds hx) ((cg.continuousAt (hO.mem_nhds hx)).eventually (Ioo_mem_nhds (gx ▸ ht.1) (gx ▸ ht.2)))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have h4 : ∀ y ∈ Icc x (x + ε / 2), y ∈ s.ray ∧ g y ∈ Ioo lo hi := fun y hy => h3 y (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hlt : x < x + ε / 2 := by linarith
  have cg' : ContinuousOn g (Icc x (x + ε / 2)) := cg.mono fun y hy => (h4 y hy).1
  rcases cg'.strictMonoOn_of_injOn_Icc' hlt.le (ig.mono fun y hy => (h4 y hy).1) with hm | hm
  · have hA : ∀ ξ ∈ I, x + (x + ε / 2 - x) * ξ ∈ Icc x (x + ε / 2) := fun ξ hξ => ⟨by nlinarith [hξ.1], by nlinarith [hξ.2]⟩
    refine ⟨x, x + ε / 2, fun ξ => g (x + (x + ε / 2 - x) * ξ), hlt.ne, cg'.comp (by fun_prop) hA,
      fun a ha b hb hab => hm (hA a ha) (hA b hb) (by nlinarith), fun ξ hξ => ⟨(h4 _ (hA ξ hξ)).2, ((hg' _ (h4 _ (hA ξ hξ)).1).2).symm⟩⟩
  · have hA : ∀ ξ ∈ I, x + ε / 2 + (x - (x + ε / 2)) * ξ ∈ Icc x (x + ε / 2) := fun ξ hξ => ⟨by nlinarith [hξ.2], by nlinarith [hξ.1]⟩
    refine ⟨x + ε / 2, x, fun ξ => g (x + ε / 2 + (x - (x + ε / 2)) * ξ), hlt.ne', cg'.comp (by fun_prop) hA,
      fun a ha b hb hab => hm (hA b hb) (hA a ha) (by nlinarith), fun ξ hξ => ⟨(h4 _ (hA ξ hξ)).2, ((hg' _ (h4 _ (hA ξ hξ)).1).2).symm⟩⟩

/-- **A chord has thin zigzags at every time.** -/
theorem exists_zig {c : Curve} (hs : c.Simple) (hh : halfChord c) {F : ℝ → Sph} (hF : ContinuousOn F I) (iF : InjOn F I)
    (hc : F '' I = c.trace) (hE : ∀ u ∈ Ioo (0 : ℝ) 1, F u ≠ pt 0 ∧ F u ≠ pole) {lo hi : ℝ} (h0 : 0 ≤ lo) (hlt : lo < hi) (h1 : hi ≤ 1) :
    ∃ t₁ t₂ Γ ρ, lo < t₁ ∧ t₂ < hi ∧ Zig F t₁ t₂ Γ ρ := by
  set t := (lo + hi) / 2 with htd
  have ht : t ∈ Ioo lo hi := ⟨by rw [htd]; linarith, by rw [htd]; linarith⟩
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt ht.1, ht.2.trans_le h1⟩
  obtain ⟨K, s, x, cK, iK, hK, hx, e, hr⟩ := chart_at hs hh (hc ▸ ⟨t, ⟨ht'.1.le, ht'.2.le⟩, rfl⟩) (hE t ht').1 (hE t ht').2
  obtain ⟨u, v, γ, huv, cγ, mγ, hγ⟩ := line_at hF iF cK iK hx ht h0 h1 e (fun y hy => hc ▸ hr y hy)
  set t₁ := γ 0
  set t₂ := γ 1
  have t12 : t₁ < t₂ := mγ I0 I1 one_pos
  have m1 := (hγ 0 I0).1
  have m2 := (hγ 1 I1).1
  have hd : 0 < t₂ - t₁ := sub_pos.2 t12
  set σ : ℝ → ℝ := fun s => (s - t₁) / (t₂ - t₁) with hσ
  have cσ : Continuous σ := by rw [hσ]; fun_prop
  have sI : ∀ w ∈ Icc t₁ t₂, σ w ∈ I := fun w hw => ⟨div_nonneg (by linarith [hw.1]) hd.le, (div_le_one hd).2 (by linarith [hw.2])⟩
  have sO : ∀ w ∈ Ioo t₁ t₂, σ w ∈ Ioo (0 : ℝ) 1 := fun w hw => ⟨div_pos (by linarith [hw.1]) hd, (div_lt_one hd).2 (by linarith [hw.2])⟩
  have s1 : σ t₁ = 0 := by simp [hσ]
  have s2 : σ t₂ = 1 := div_self hd.ne'
  have si : ∀ a b, σ a = σ b → a = b := fun a b h => by
    have := (div_left_inj' hd.ne').1 h; linarith
  set Z : ℝ → ℝ → ℂ := fun h w => ((u + (v - u) * zx (σ w) : ℝ) : ℂ) + ((h * zy (σ w) : ℝ) : ℂ) * Complex.I with hZ
  have Zre : ∀ h w, (Z h w).re = u + (v - u) * zx (σ w) := fun h w => by simp [hZ]
  have Zim : ∀ h w, (Z h w).im = h * zy (σ w) := fun h w => by simp [hZ]
  have Zc : Continuous fun z : ℝ × ℝ => Z z.1 z.2 := by
    have a1 := zx_cont.comp (cσ.comp (continuous_snd (X := ℝ) (Y := ℝ)))
    have a2 := zy_cont.comp (cσ.comp (continuous_snd (X := ℝ) (Y := ℝ)))
    refine Continuous.add (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul a1)))
      ((Complex.continuous_ofReal.comp (continuous_fst.mul a2)).mul continuous_const)
  have Zcl : ∀ h ∈ I, ∀ w ∈ Icc t₁ t₂, pt (Z h w) ∈ closure half := fun h hh w hw =>
    N4_5.pt_mem_closure_half (by rw [Zim]; exact mul_nonneg hh.1 (zy_nonneg (sI w hw)))
  have Zh : ∀ h ∈ Ioc (0 : ℝ) 1, ∀ w ∈ Ioo t₁ t₂, pt (Z h w) ∈ half := fun h hh w hw =>
    ⟨Z h w, by show 0 < (Z h w).im; rw [Zim]; exact mul_pos hh.1 (zy_pos (sO w hw)), rfl⟩
  set Γ : ℝ → ℝ → Sph := fun h w => if w ∈ Ioo t₁ t₂ then K (pt (Z h w)) else F w with hΓ
  set ρ : ℝ → ℝ := fun w => if w ∈ Ioo t₁ t₂ then γ (zx (σ w)) else w with hρ
  have x0 : zx 0 = 0 := by norm_num [zx, zp]
  have x1 : zx 1 = 1 := by norm_num [zx, zp]
  have y0 : zy 0 = 0 := by norm_num [zy]
  have y1 : zy 1 = 0 := by norm_num [zy]
  have Zr : ∀ h w, h * zy (σ w) = 0 → pt (Z h w) = realPt (u + (v - u) * zx (σ w)) := fun h w h2 => by
    show pt (Z h w) = pt _
    congr 1
    rw [hZ]; simp only [h2]; simp
  have Γin : ∀ h, ∀ w ∈ Icc t₁ t₂, Γ h w = K (pt (Z h w)) := fun h w hw => by
    by_cases hw' : w ∈ Ioo t₁ t₂
    · exact ite_eq_left hw'
    · refine (ite_eq_right hw').trans ?_
      rcases eq_or_lt_of_le hw.1 with h2 | h2
      · subst h2
        rw [Zr _ _ (by rw [s1, y0, mul_zero]), s1, x0]; exact (hγ 0 I0).2.symm
      · have h3 : w = t₂ := le_antisymm hw.2 (not_lt.1 fun h3 => hw' ⟨h2, h3⟩)
        subst h3
        rw [Zr _ _ (by rw [s2, y1, mul_zero]), s2, x1]; exact (hγ 1 I1).2.symm
  have ρin : ∀ w ∈ Icc t₁ t₂, ρ w = γ (zx (σ w)) := fun w hw => by
    by_cases hw' : w ∈ Ioo t₁ t₂
    · exact ite_eq_left hw'
    · refine (ite_eq_right hw').trans ?_
      rcases eq_or_lt_of_le hw.1 with h2 | h2
      · rw [← h2, s1, x0]
      · rw [le_antisymm hw.2 (not_lt.1 fun h3 => hw' ⟨h2, h3⟩), s2, x1]
  have cov : I ⊆ (Icc 0 t₁ ∪ Icc t₁ t₂) ∪ Icc t₂ 1 := fun w hw => by
    rcases le_total w t₁ with h2 | h2
    · exact Or.inl (Or.inl ⟨hw.1, h2⟩)
    · rcases le_total w t₂ with h3 | h3
      · exact Or.inl (Or.inr ⟨h2, h3⟩)
      · exact Or.inr ⟨h3, hw.2⟩
  have l1 : ∀ w ∈ Icc 0 t₁, w ∉ Ioo t₁ t₂ ∧ w ∈ I := fun w hw => ⟨fun h => by linarith [h.1, hw.2], hw.1, by linarith [hw.2, m1.2]⟩
  have l2 : ∀ w ∈ Icc t₂ 1, w ∉ Ioo t₁ t₂ ∧ w ∈ I := fun w hw => ⟨fun h => by linarith [h.2, hw.1], by linarith [hw.1, m2.1], hw.2⟩
  refine ⟨t₁, t₂, Γ, ρ, m1.1, m2.2, t12, ?_, fun h hh' a ha b hb e2 => ?_, fun h hh' w hw => ?_, fun h w hw => ite_eq_right hw, fun w => ?_, ?_,
    fun w hw => ?_, fun w hw => ite_eq_right hw, ?_⟩
  · have b1 : ContinuousOn (fun z : ℝ × ℝ => Γ z.1 z.2) (I ×ˢ Icc 0 t₁) :=
      (hF.comp continuousOn_snd fun z hz => (l1 _ hz.2).2).congr fun z hz => ite_eq_right (l1 _ hz.2).1
    have b3 : ContinuousOn (fun z : ℝ × ℝ => Γ z.1 z.2) (I ×ˢ Icc t₂ 1) :=
      (hF.comp continuousOn_snd fun z hz => (l2 _ hz.2).2).congr fun z hz => ite_eq_right (l2 _ hz.2).1
    have b2 : ContinuousOn (fun z : ℝ × ℝ => Γ z.1 z.2) (I ×ˢ Icc t₁ t₂) :=
      (cK.comp ((OnePoint.continuous_coe.comp Zc).continuousOn) fun z hz => Zcl _ hz.1 _ hz.2).congr fun z hz => Γin _ _ hz.2
    have c0 : IsClosed (I : Set ℝ) := isClosed_Icc
    refine ((b1.union_of_isClosed b2 (c0.prod isClosed_Icc) (c0.prod isClosed_Icc)).union_of_isClosed b3
      ((c0.prod isClosed_Icc).union (c0.prod isClosed_Icc)) (c0.prod isClosed_Icc)).mono fun z hz => ?_
    rcases cov hz.2 with (h2 | h2) | h2
    · exact Or.inl (Or.inl ⟨hz.1, h2⟩)
    · exact Or.inl (Or.inr ⟨hz.1, h2⟩)
    · exact Or.inr ⟨hz.1, h2⟩
  · have hI : h ∈ I := ⟨hh'.1.le, hh'.2⟩
    have mix : ∀ a ∈ Ioo t₁ t₂, ∀ b ∈ I, b ∉ Ioo t₁ t₂ → Γ h a ≠ Γ h b := fun a ha b hb hb' e3 => by
      rw [show Γ h a = K (pt (Z h a)) from ite_eq_left ha, show Γ h b = F b from ite_eq_right hb'] at e3
      exact (hK _ (Zh h hh' a ha)).2 (e3 ▸ hc ▸ ⟨b, hb, rfl⟩)
    by_cases ha' : a ∈ Ioo t₁ t₂ <;> by_cases hb' : b ∈ Ioo t₁ t₂
    · rw [show Γ h a = K (pt (Z h a)) from ite_eq_left ha', show Γ h b = K (pt (Z h b)) from ite_eq_left hb'] at e2
      have e3 : Z h a = Z h b := OnePoint.coe_injective (iK (Zcl h hI a (Ioo_subset_Icc_self ha')) (Zcl h hI b (Ioo_subset_Icc_self hb')) e2)
      have e4 := congrArg Complex.re e3
      have e5 := congrArg Complex.im e3
      rw [Zre, Zre] at e4
      rw [Zim, Zim] at e5
      exact si a b (zxy_inj (mul_left_cancel₀ (sub_ne_zero.2 huv.symm) (add_left_cancel e4)) (mul_left_cancel₀ hh'.1.ne' e5))
    · exact absurd e2 (mix a ha' b hb hb')
    · exact absurd e2.symm (mix b hb' a ha ha')
    · rw [show Γ h a = F a from ite_eq_right ha', show Γ h b = F b from ite_eq_right hb'] at e2
      exact iF ha hb e2
  · rw [show Γ h w = K (pt (Z h w)) from ite_eq_left hw]
    exact (hK _ (Zh h hh' w hw)).1
  · by_cases hw : w ∈ Ioo t₁ t₂
    · have hw' := Ioo_subset_Icc_self hw
      rw [Γin _ _ hw', ρin _ hw', Zr _ _ (zero_mul _)]
      exact (hγ _ (zx_mem (sI w hw'))).2
    · rw [show Γ 0 w = F w from ite_eq_right hw, show ρ w = w from ite_eq_right hw]
  · have b1 : ContinuousOn ρ (Icc 0 t₁) := continuousOn_id.congr fun w hw => ite_eq_right (l1 _ hw).1
    have b3 : ContinuousOn ρ (Icc t₂ 1) := continuousOn_id.congr fun w hw => ite_eq_right (l2 _ hw).1
    have b2 : ContinuousOn ρ (Icc t₁ t₂) := (cγ.comp (zx_cont.comp cσ).continuousOn fun w hw => zx_mem (sI w hw)).congr ρin
    exact ((b1.union_of_isClosed b2 isClosed_Icc isClosed_Icc).union_of_isClosed b3 (isClosed_Icc.union isClosed_Icc) isClosed_Icc).mono cov
  · rw [ρin w hw]
    have h2 := zx_mem (sI w hw)
    exact ⟨mγ.monotoneOn I0 h2 h2.1, mγ.monotoneOn h2 I1 h2.2⟩
  · have ev : ∀ r : ℝ, σ (t₁ + r * (t₂ - t₁)) = r := fun r => by
      show (t₁ + r * (t₂ - t₁) - t₁) / (t₂ - t₁) = r
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hd.ne']
    have z1 : zx (3 / 16) = 5 / 8 := by norm_num [zx, zp]
    have z2 : zx (3 / 8) = 1 / 2 := by norm_num [zx, zp]
    have b1 : t₁ < t₁ + 3 / 16 * (t₂ - t₁) := by linarith
    have b2 : t₁ + 3 / 16 * (t₂ - t₁) < t₁ + 3 / 8 * (t₂ - t₁) := by linarith
    have b3 : t₁ + 3 / 8 * (t₂ - t₁) < t₂ := by linarith
    refine ⟨_, _, b1, b2, b3, ?_⟩
    rw [ρin _ ⟨(b1.trans b2).le, b3.le⟩, ρin _ ⟨b1.le, (b2.trans b3).le⟩, ev, ev, z1, z2]
    exact mγ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

end IGBlueprint.Lib.N11_4Sdj

end
