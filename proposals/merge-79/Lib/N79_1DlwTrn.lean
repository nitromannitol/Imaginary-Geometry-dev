import IGBlueprint.Lib.N79_1DlwArc

/-!
# 79.1, `EdgeHeights` and `EdgeSides`: the turns of the old edge

`edge_up`: near a height where the closed reading map takes the inner edge of `J` to the inner edge of `I` it is strictly increasing. `turn`: **such a height is not a driver;
it lies between the same marks of `J` as its image lies between those of `I`, on the same turn, and is a force mark if its image is one.**
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dlw

open IGBlueprint AnnularCut IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Tail Set Filter Topology IGBlueprint.Lib.N79_1RingEdge
open scoped Real Classical

variable {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

/-- The height at which the closed map reads the height `y` of the inner edge. -/
def ht (Φc : ℂ → ℂ) (y : ℝ) : ℝ := (Φc ((y : ℂ) * Complex.I)).im

/-- Near `y` the inner edge goes to the inner edge. -/
def Old (Φc : ℂ → ℂ) (y : ℝ) : Prop := ∀ᶠ t : ℝ in 𝓝 y, (Φc ((t : ℂ) * Complex.I)).re = 0

theorem Old.at {y : ℝ} (h : Old Φc y) : Φc ((y : ℂ) * Complex.I) = (ht Φc y : ℂ) * Complex.I := by
  have := h.self_of_nhds
  apply Complex.ext <;> simp [this, ht]

section
variable (hJ : J.marked) (hc : Closes I J Φ Φc)
include hJ hc

theorem on_edge (y : ℝ) : (y : ℂ) * Complex.I ∈ closedStrip J.modulus := by
  show ((y : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
  simpa using hJ.2.2.2.1.le

theorem cont_ht : Continuous fun y : ℝ => Φc ((y : ℂ) * Complex.I) :=
  hc.cont.comp_continuous (by fun_prop) (on_edge hJ hc)

theorem edge_bot (y : ℝ) : (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot := by
  have hm := hJ.2.2.2.1
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have e : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
  rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
  exact ⟨by simp, by simpa using hm.le⟩

theorem lim (y : ℝ) : Tendsto Φ (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (Φc ((y : ℂ) * Complex.I))) :=
  ((hc.cont _ (on_edge hJ hc y)).mono_left (nhdsWithin_mono _ fun _ hz => ⟨hz.1.le, hz.2.le⟩)).congr'
    (eventually_mem_nhdsWithin.mono fun _ hz => hc.eq hz)

theorem period (hI : I.marked) (hr : Reads I (A.part 0 T) J Φ) (y : ℝ) (n : ℤ) :
    Φc (((y + n * fullTurn : ℝ) : ℂ) * Complex.I) = Φc ((y : ℂ) * Complex.I) + n * τ := by
  have := edge_bot hJ hc y
  have e : ((y + n * fullTurn : ℝ) : ℂ) * Complex.I = (y : ℂ) * Complex.I + n * τ := by simp [τ, fullTurn]; ring
  have sub : J.openStrip ⊆ closedStrip J.modulus := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have mv : ∀ w ∈ closedStrip J.modulus, w + n * τ ∈ closedStrip J.modulus := fun w hw => by
    show (w + n * τ).re ∈ Icc 0 J.modulus; rw [add_int_re]; exact hw
  have h1 : Tendsto (fun w => Φc (w + n * τ)) (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (Φc ((y : ℂ) * Complex.I + n * τ))) :=
    ((hc.cont.comp (f := fun w => w + n * τ) (Continuous.continuousOn (by fun_prop)) mv) _ (on_edge hJ hc y)).mono_left (nhdsWithin_mono _ sub)
  have h2 : Tendsto (fun w => Φc w + n * τ) (𝓝[J.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (Φc ((y : ℂ) * Complex.I) + n * τ)) :=
    ((hc.cont _ (on_edge hJ hc y)).mono_left (nhdsWithin_mono _ sub)).add_const _
  rw [e]
  exact tendsto_nhds_unique h1 (h2.congr' (eventually_mem_nhdsWithin.mono fun w hw =>
    (Root79Line2.reads_period hI hJ hc (fun w hw => (hr.2.1 w hw).1) w hw n).symm))

theorem ht_period (hI : I.marked) (hr : Reads I (A.part 0 T) J Φ) (y : ℝ) (n : ℤ) : ht Φc (y + n * fullTurn) = ht Φc y + n * fullTurn := by
  unfold ht; rw [period hJ hc hI hr, add_int_im]; rfl

theorem old_period (hI : I.marked) (hr : Reads I (A.part 0 T) J Φ) {y : ℝ} (h : Old Φc y) (n : ℤ) : Old Φc (y + n * fullTurn) := by
  have h1 : Tendsto (fun t : ℝ => t + (-n : ℤ) * fullTurn) (𝓝 (y + n * fullTurn)) (𝓝 y) := by
    have : Continuous fun t : ℝ => t + ((-n : ℤ) : ℝ) * fullTurn := by fun_prop
    simpa using this.tendsto (y + n * fullTurn)
  refine (h1.eventually h).mono fun t ht => ?_
  rw [period hJ hc hI hr, add_int_re] at ht
  exact ht

/-- **On the old edge the reading is strictly increasing.** -/
theorem edge_up (hI : I.marked) (hr : Reads I (A.part 0 T) J Φ) {y y' : ℝ} (hy : y < y')
    (h : ∀ t ∈ Icc y y', (Φc ((t : ℂ) * Complex.I)).re = 0) : ht Φc y < ht Φc y' := by
  have hm := hJ.2.2.2.1
  obtain ⟨M, hM⟩ := hc.near
  have hmaps : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip := fun w hw => (hr.2.1 w hw).1
  have ax : ∀ t ∈ Icc y y', Φc ((t : ℂ) * Complex.I) = (ht Φc t : ℂ) * Complex.I := fun t ht' => by
    apply Complex.ext <;> simp [h t ht', ht]
  have mono : ∀ s ∈ Icc y y', ∀ t ∈ Icc y y', s < t → ht Φc s ≤ ht Φc t := fun s hs t ht' hst =>
    Root79Line2.edge_order hm hc.cont (fun w hw => (hc.maps w hw).1) hM (Root79Line2.reads_inj hI hJ hc hmaps)
      (fun w hw => by rw [hc.eq (show w ∈ J.openStrip from hw)]; exact (hmaps w hw).1) hst (ax s hs) (ax t ht')
  have iy : y ∈ Icc y y' := ⟨le_rfl, hy.le⟩
  have iy' : y' ∈ Icc y y' := ⟨hy.le, le_rfl⟩
  refine lt_of_le_of_ne (mono y iy y' iy' hy) fun e => ?_
  have hconst : ∀ t ∈ Ioo y y', J.logPoint ((t : ℂ) * Complex.I) = J.logPoint ((y : ℂ) * Complex.I) := fun t ht' => by
    have it := Ioo_subset_Icc_self ht'
    have e1 : ht Φc t = ht Φc y := le_antisymm (e ▸ mono t it y' iy' ht'.2) (mono y iy t it ht'.1)
    rw [← hc.comm _ (on_edge hJ hc t), ← hc.comm _ (on_edge hJ hc y), ax t it, ax y iy, e1]
  obtain ⟨c, hc'⟩ := OnePoint.ne_infty_iff_exists.1 ((strip_facts J hJ).fin ((y : ℂ) * Complex.I) (by simpa using hm))
  exact Root79Line2.not_const_edge hJ c hy fun t ht' => (hconst t ht').trans hc'.symm

omit hJ hc in
/-- An interval of heights around an old one. -/
theorem old_ball {y : ℝ} (h : Old Φc y) : ∃ r > 0, ∀ t, |t - y| < r → (Φc ((t : ℂ) * Complex.I)).re = 0 := by
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨r, r0, fun t ht' => hr (by rwa [Real.dist_eq])⟩

/-- **The image is in the arc `[P, Q]`** if near `y` the reading is there or on one translate of the grown piece. -/
theorem in_arc (hI : I.marked) (hr : Reads I (A.part 0 T) J Φ) (hA : LineData I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T))
    {a b P Q : ℝ} (n : ℤ) (h : ∀ t ∈ Icc a b, (∃ s ∈ Icc P Q, Φc ((t : ℂ) * Complex.I) = s * Complex.I) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, Φc ((t : ℂ) * Complex.I) = value ((A.part 0 T).run u) + n * τ)
    {y : ℝ} (hy : y ∈ Ioo a b) (ho : Old Φc y) : ht Φc y ∈ Ioo P Q := by
  obtain ⟨r, r0, hball⟩ := old_ball ho
  have cg : Continuous (ht Φc) := Complex.continuous_im.comp (cont_ht hJ hc)
  have closed : ∀ t ∈ Ioo a b, |t - y| < r → ht Φc t ∈ Icc P Q := by
    intro t ht' hd
    by_contra hn
    have h1 : ∀ᶠ x in 𝓝 t, ht Φc x ∉ Icc P Q ∧ x ∈ Ioo a b ∧ |x - y| < r :=
      (cg.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hn)).and ((show ∀ᶠ x in 𝓝 t, x ∈ Ioo a b from isOpen_Ioo.mem_nhds ht').and
        ((show Continuous fun x : ℝ => |x - y| by fun_prop).continuousAt.eventually (gt_mem_nhds hd)))
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 h1
    have near : ∀ x ∈ Icc t (t + ε / 2), ht Φc x ∉ Icc P Q ∧ x ∈ Ioo a b ∧ |x - y| < r := fun x hx =>
      hε (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
    have lt := edge_up hJ hc hI hr (show t < t + ε / 2 by linarith) fun x hx => hball x (near x hx).2.2
    obtain ⟨s, h2, h3⟩ := gap hI hJ hA hT hs lt n
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc (show t ≤ t + ε / 2 by linarith) cg.continuousOn h2
    have n1 := near x hx
    have e' : Φc ((x : ℂ) * Complex.I) = (s : ℂ) * Complex.I := by
      rw [← e]; apply Complex.ext <;> simp [hball x n1.2.2, ht]
    rcases h x (Ioo_subset_Icc_self n1.2.1) with ⟨s', h4, h5⟩ | ⟨u, hu, h5⟩
    · refine n1.1 ?_
      have : ht Φc x = s' := by unfold ht; rw [h5]; simp
      rw [this]; exact h4
    · exact h3 u hu (e'.symm.trans h5)
  set δ := min (r / 2) (min ((y - a) / 2) ((b - y) / 2)) with hδ
  have δ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
  have d1 : δ ≤ r / 2 := min_le_left _ _
  have d2 : δ ≤ (y - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ (b - y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have b1 : ∀ x ∈ Icc (y - δ) (y + δ), |x - y| < r := fun x hx => by
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have u1 := edge_up hJ hc hI hr (show y - δ < y by linarith) fun x hx => hball x (b1 x ⟨hx.1, by linarith [hx.2]⟩)
  have u2 := edge_up hJ hc hI hr (show y < y + δ by linarith) fun x hx => hball x (b1 x ⟨by linarith [hx.1], hx.2⟩)
  have c1 := closed (y - δ) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (b1 _ ⟨le_rfl, by linarith⟩)
  have c2 := closed (y + δ) ⟨by linarith [hy.1], by linarith [hy.2]⟩ (b1 _ ⟨by linarith, le_rfl⟩)
  exact ⟨c1.1.trans_lt u1, u2.trans_le c2.2⟩

end

/-- **The turns of the old edge.** -/
theorem turn (hI : I.marked) (hJ : J.marked) (hsJ : J.separated) (hA : LineData I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T))
    (hr : Reads I (A.part 0 T) J Φ) (hc : Closes I J Φ Φc) {y : ℝ} (ho : Old Φc y) :
    ∃ n : ℤ, (y - n * fullTurn ∈ Ioo J.driver J.force ∧ ht Φc y - n * fullTurn ∈ Ioo I.driver I.force) ∨
      (y - n * fullTurn = J.force ∧ ht Φc y - n * fullTurn = I.force) ∨
      (y - n * fullTurn ∈ Ioo J.force (J.driver + fullTurn) ∧ ht Φc y - n * fullTurn ∈ Ioo I.force (I.driver + fullTurn)) := by
  have hft : 0 < fullTurn := by unfold fullTurn; positivity
  have h1 : J.driver < J.force := by linarith [hsJ.1]
  have h2 : J.force < J.driver + fullTurn := by linarith [hsJ.2]
  have val : ∀ (t : ℝ) (z : ℂ), Tendsto Φ (𝓝[J.openStrip] ((t : ℂ) * Complex.I)) (𝓝 z) → Φc ((t : ℂ) * Complex.I) = z := fun t z h => by
    have := edge_bot hJ hc t
    exact tendsto_nhds_unique (lim hJ hc t) h
  have low : ∀ t ∈ Ioo J.driver J.force, Old Φc t → ht Φc t ∈ Ioo I.driver I.force := fun t ht' hot =>
    in_arc hJ hc hI hr hA hT hs 0 (fun x hx => by
      obtain ⟨z, m, l⟩ := hr.2.2.2.2.1 x hx
      rw [val x z l]
      rcases arm_low hI hA hT hs m with h | ⟨u, hu, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, by rw [e]; simp⟩) ht' hot
  have high : ∀ t ∈ Ioo J.force (J.driver + fullTurn), Old Φc t → ht Φc t ∈ Ioo I.force (I.driver + fullTurn) := fun t ht' hot =>
    in_arc hJ hc hI hr hA hT hs 1 (fun x hx => by
      obtain ⟨z, m, l⟩ := hr.2.2.2.2.2 x hx
      rw [val x z l]
      rcases arm_high hI hA hT hs m with h | ⟨u, hu, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, by rw [e]; simp⟩) ht' hot
  have cg : Continuous (ht Φc) := Complex.continuous_im.comp (cont_ht hJ hc)
  -- limits from one side
  have right : ∀ {t c P : ℝ}, Old Φc t → t < c → (∀ x ∈ Ioo t c, Old Φc x → P < ht Φc x) → P ≤ ht Φc t := fun {t c P} hot htc h =>
    ge_of_tendsto (cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (ht Φc) (𝓝[>] t) _)
      ((show ∀ᶠ x in 𝓝[>] t, x ∈ Ioo t c from Ioo_mem_nhdsGT htc).mp (((eventually_eventually_nhds.2 hot).filter_mono nhdsWithin_le_nhds).mono fun x hx hx' => (h x hx' hx).le))
  have left : ∀ {t c P : ℝ}, Old Φc t → c < t → (∀ x ∈ Ioo c t, Old Φc x → ht Φc x < P) → ht Φc t ≤ P := fun {t c P} hot htc h =>
    le_of_tendsto (cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto (ht Φc) (𝓝[<] t) _)
      ((show ∀ᶠ x in 𝓝[<] t, x ∈ Ioo c t from Ioo_mem_nhdsLT htc).mp (((eventually_eventually_nhds.2 hot).filter_mono nhdsWithin_le_nhds).mono fun x hx hx' => (h x hx' hx).le))
  set n : ℤ := ⌊(y - J.driver) / fullTurn⌋ with hn
  have f1 : (n : ℝ) * fullTurn ≤ y - J.driver := (le_div_iff₀ hft).1 (Int.floor_le _)
  have f2 : y - J.driver < (n + 1) * fullTurn := (div_lt_iff₀ hft).1 (Int.lt_floor_add_one _)
  set t : ℝ := y - n * fullTurn with ht0
  have et : t = y + (-n : ℤ) * fullTurn := by rw [ht0]; push_cast; ring
  have eg : ht Φc y - n * fullTurn = ht Φc t := by rw [et, ht_period hJ hc hI hr]; push_cast; ring
  have hot : Old Φc t := et ▸ old_period hJ hc hI hr ho (-n)
  have t1 : J.driver ≤ t := by linarith
  have t2 : t < J.driver + fullTurn := by linarith
  refine ⟨n, ?_⟩
  rw [eg]
  rcases t1.eq_or_lt with e | t1
  · -- the driver is not on the old edge
    exfalso
    have g1 : I.driver ≤ ht Φc t := right hot (e ▸ h1) fun x hx hox => (low x (e ▸ hx) hox).1
    have g2 : ht Φc t ≤ I.driver := left hot (show J.force - fullTurn < t by linarith) fun x hx hox => by
      have h3 := high (x + (1 : ℤ) * fullTurn) ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩ (old_period hJ hc hI hr hox 1)
      rw [ht_period hJ hc hI hr] at h3
      have := h3.2; push_cast at this; linarith
    obtain ⟨-, αi, -, a0, -, a1, -⟩ := line_facts I J A T hI hA hT hs
    have h4 : Φc ((t : ℂ) * Complex.I) = value (A.part 0 T).finish := by rw [← e]; exact val _ _ hr.2.2.2.1
    have h5 := hot.at
    rw [le_antisymm g2 g1, h4, ← a1, ← a0] at h5
    exact zero_ne_one (αi ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h5.symm)
  · rcases lt_trichotomy t J.force with h | h | h
    · exact Or.inl ⟨⟨t1, h⟩, low t ⟨t1, h⟩ hot⟩
    · refine Or.inr (Or.inl ⟨h, le_antisymm ?_ ?_⟩)
      · exact left hot t1 fun x hx hox => (low x ⟨hx.1, hx.2.trans_le h.le⟩ hox).2
      · exact right hot t2 fun x hx hox => (high x ⟨h ▸ hx.1, hx.2⟩ hox).1
    · exact Or.inr (Or.inr ⟨⟨h, t2⟩, high t ⟨h, t2⟩ hot⟩)

end IGBlueprint.Lib.N79_1Dlw
