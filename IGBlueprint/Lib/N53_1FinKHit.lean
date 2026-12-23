import IGBlueprint.Lib.N53_1FinKSub
import IGBlueprint.Lib.N63_1FinCvd

/-!
# Node 53.1, `HostStep`: a represented stretch seen through a chart

`new_map`: a new stretch of the image `c.map Φ` comes from a new stretch of `c`. `hit_sub`: if each new stretch of `c` is represented by the curves `R i`, then the
new stretches of `c.map Φ`, without their beginnings, are pieces of the images of the curves `R i`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N43_1Fin (New RepF RepW ex run_ex)
open IGBlueprint.Lib.N63_1Fin (Mvs subarc_part subarc_trans sub_clock)

local notation "I" => unitInterval

theorem mvs_run {c : Curve} {r r' : ℝ} (hr : r ∈ I) (hr' : r' ∈ I) (h : c.run r ≠ c.run r') : Mvs c.run := by
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  have h1 := N47_2Fin.no_rest c ha hb hab hn
  exact h ((h1 r hr).trans (h1 r' hr').symm)

/-- A shorter stretch is a piece of a longer one. -/
theorem part_sub {c : Curve} {a a' b : ℝ} (h : a ≤ a') (hb : a' ≤ b) : (c.part a' b).subarc (c.part a b) := by
  rcases (h.trans hb).eq_or_lt with e | hlt
  · have h1 : a' = a := le_antisymm (e ▸ hb) h
    rw [h1]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by
      obtain ⟨κ, k0, k1, -, -, -, hk⟩ := sub_clock c a b
      have := hk 0 1 le_rfl zero_le_one le_rfl
      rw [k0, k1] at this
      rw [this]; congr 1 <;> ring⟩
  · obtain ⟨κ, -, -, -, km, kmo, hk⟩ := sub_clock c a b
    have hd := sub_pos.2 hlt
    have m1 : (a' - a) / (b - a) ∈ I := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    refine ⟨κ ((a' - a) / (b - a)), km m1, κ 1, ⟨kmo m1 ⟨zero_le_one, le_rfl⟩ m1.2, (km ⟨zero_le_one, le_rfl⟩).2⟩, ?_⟩
    rw [hk _ _ m1.1 m1.2 le_rfl, mul_div_cancel₀ _ hd.ne']
    congr 1 <;> ring

variable {ι : Type} {c : Curve} {Φ : SphereMap} {R : ι → Curve}

/-- **From represented stretches to pieces, through a chart.** -/
theorem hit_sub (hΦ : ContinuousOn Φ c.trace) (hi : InjOn Φ c.trace) (hR : ∀ i, ContinuousOn Φ (R i).trace) {S : Set ℂ} (hc : c.trace ⊆ pt '' S)
    (h : ∀ t t', 0 < t → t < t' → t' ≤ 1 → New c.rep t t' → ∀ O : Set ℂ, IsOpen O → c.run t ∈ pt '' O → ∃ i, RepF (pt '' O) (c.part t t') (R i))
    {r a b : ℝ} (hr : 0 < r) (hra : r < a) (hab : a < b) (hb : b ≤ 1) (hN : New (c.map Φ).rep r b) : ∃ i, ((c.map Φ).part a b).subarc ((R i).map Φ) := by
  have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hrc := (N17_2Window.continuous_run c).continuousOn (s := I)
  have hγ : ContinuousOn (fun s => Φ (c.run s)) I := hΦ.comp hrc fun u hu => mem_image_of_mem _ hu
  obtain ⟨φ, hφ⟩ := exists_clocked hγ
  have mr : r ∈ I := ⟨hr.le, (hra.trans hab).le.trans hb⟩
  have ma : a ∈ I := ⟨(hr.trans hra).le, hab.le.trans hb⟩
  have mb : b ∈ I := ⟨(hr.trans (hra.trans hab)).le, hb⟩
  obtain ⟨r', hr', er⟩ := hφ.surj mr
  obtain ⟨a', ha', ea⟩ := hφ.surj ma
  obtain ⟨b', hb', eb⟩ := hφ.surj mb
  have hrun : ∀ u ∈ I, (c.map Φ).run (φ u) = Φ (c.run u) := hφ.run
  have hlt : ∀ {x y}, x ∈ I → y ∈ I → φ x < φ y → x < y := fun hx hy e => not_le.1 fun e' => e.not_ge (hφ.mono hy hx e')
  have hra' : r' < a' := hlt hr' ha' (by rw [er, ea]; exact hra)
  have hab' : a' < b' := hlt ha' hb' (by rw [ea, eb]; exact hab)
  have hr0 : 0 < r' := hlt z0 hr' (by rw [hφ.zero, er]; exact hr)
  obtain ⟨hN1, hN2⟩ := hN
  have hN1' : InjOn (c.map Φ).run (Icc r b) := fun x hx y hy e => hN1 hx hy (by rwa [← run_ex, ← run_ex])
  have hmv : Mvs c.run := mvs_run hr' hb' fun e => by
    have h1 := hN1' ⟨le_rfl, (hra.trans hab).le⟩ ⟨(hra.trans hab).le, le_rfl⟩ (by rw [← er, ← eb, hrun _ hr', hrun _ hb', e])
    linarith
  have hφs : StrictMonoOn φ I := Clocked.strict hφ fun x y hx hxy hy => by
    obtain ⟨t, ht, hne⟩ := hmv x ⟨hx, hxy.le.trans hy⟩ y ⟨hx.trans hxy.le, hy⟩ hxy
    exact ⟨t, ht, fun e => hne (hi ⟨t, ⟨hx.trans ht.1, ht.2.trans hy⟩, rfl⟩ ⟨x, ⟨hx, hxy.le.trans hy⟩, rfl⟩ e)⟩
  have hsub : Icc r' b' ⊆ I := Icc_subset_Icc hr'.1 hb'.2
  have hmem : ∀ {x}, x ∈ Icc r' b' → φ x ∈ Icc r b := fun hx => ⟨er ▸ hφ.mono hr' (hsub hx) hx.1, eb ▸ hφ.mono (hsub hx) hb' hx.2⟩
  have hinj : InjOn c.run (Icc r' b') := fun x hx y hy e => by
    refine hφs.injOn (hsub hx) (hsub hy) (hN1' (hmem hx) (hmem hy) ?_)
    rw [hrun _ (hsub hx), hrun _ (hsub hy), e]
  have hnew : New c.rep r' b' := by
    refine ⟨fun x hx y hy e => hinj hx hy (by rwa [run_ex, run_ex]), Set.disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have hx' : x ∈ I := ⟨hx.1, hx.2.le.trans hr'.2⟩
    refine Set.disjoint_left.1 hN2 ⟨φ x, ⟨(hφ.maps hx').1, er ▸ hφs hx' hr' hx.2⟩, rfl⟩ ⟨φ y, hmem hy, ?_⟩
    rw [← run_ex, ← run_ex] at e
    rw [← run_ex, ← run_ex, hrun _ hx', hrun _ (hsub hy), e]
  -- a neighbourhood of the beginning which does not meet the rest
  have hval : ∀ {x}, x ∈ I → pt (value (c.run x)) = c.run x := fun {x} hx => by
    obtain ⟨v, -, e⟩ := hc ⟨x, hx, rfl⟩
    rw [← e]; rfl
  have hcl : IsClosed (c.run '' Icc a' b') := (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  obtain ⟨i, s, t, t', W, -⟩ := (h r' b' hr0 (hra'.trans hab') hb'.2 hnew (pt ⁻¹' (c.run '' Icc a' b')ᶜ) (hcl.isOpen_compl.preimage OnePoint.continuous_coe)
    ⟨value (c.run r'), by
      show pt (value (c.run r')) ∈ (c.run '' Icc a' b')ᶜ
      rw [hval hr']
      rintro ⟨y, hy, e⟩
      have := hinj ⟨hra'.le.trans hy.1, hy.2⟩ ⟨le_rfl, (hra'.trans hab').le⟩ e
      linarith [hy.1], hval hr'⟩).imp fun i hi => hi.2
  refine ⟨i, ?_⟩
  -- the piece after `s`
  obtain ⟨κ, -, k1, ks, km, kmo, hk⟩ := sub_clock c r' b'
  obtain ⟨x, hx, ex'⟩ := ks W.hs
  have hd : 0 < b' - r' := by linarith
  have h1 : c.part (r' + (b' - r') * x) b' = (R i).part t t' := by
    have h2 := hk x 1 hx.1 hx.2 le_rfl
    rw [ex', k1, show r' + (b' - r') * 1 = b' by ring] at h2
    rw [← h2]
    exact (CurveMeas.part_eq_partOf _ _ _).trans (W.eq.trans (CurveMeas.part_eq_partOf _ _ _).symm)
  have h3 : r' + (b' - r') * x < a' := by
    by_contra hcon
    have h4 : (c.part r' b').run s ∈ pt '' (pt ⁻¹' (c.run '' Icc a' b')ᶜ) := by
      rw [run_ex]; exact W.inO ⟨s, ⟨W.hs.1, le_rfl⟩, rfl⟩
    have h5 : (c.part r' b').run s = c.run (r' + (b' - r') * x) := by
      have h6 := congrArg Curve.start (hk x x hx.1 le_rfl hx.2)
      rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero, ex'] at h6
      exact h6
    rw [h5] at h4
    obtain ⟨v, hv, e⟩ := h4
    refine hv ?_
    show pt v ∈ c.run '' Icc a' b'
    rw [e]
    exact ⟨_, ⟨not_lt.1 hcon, by nlinarith [mul_le_mul_of_nonneg_left hx.2 hd.le]⟩, rfl⟩
  have h4 : (c.part a' b').subarc (R i) :=
    subarc_part W.ht.1 W.le W.ht'.2 (h1 ▸ part_sub h3.le hab'.le)
  have h5 : (c.map Φ).part a b = (c.part a' b').map Φ := by
    have hs : Icc a' b' ⊆ I := Icc_subset_Icc ha'.1 hb'.2
    have e1 : (c.map Φ).part (φ a') (φ b') = Curve.ofFun fun s => Φ (c.run (a' + (b' - a') * s)) :=
      N47_2Fin.part_of hab'.le (hφ.cont.mono hs) (hφ.mono.mono hs) fun t ht => hφ.run t (hs ht)
    rw [ea, eb] at e1
    rw [e1]
    have m1 : ∀ s ∈ I, a' + (b' - a') * s ∈ I := fun s hs' => hs (N47_2Fin.aff_mem hab'.le hs')
    exact (N62_7Fin.map_ofFun (F := fun s => c.run (a' + (b' - a') * s)) ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
      (hγ.comp (by fun_prop) m1)).symm
  rw [h5]
  exact N60_1Fin.subarc_map h4 (hR i)

end IGBlueprint.Lib.N53_1Fin
