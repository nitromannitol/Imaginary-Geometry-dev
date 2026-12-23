import IGBlueprint.Lib.N27_3FinCorner
import IGBlueprint.Lib.N27_3FinRule
import IGBlueprint.Lib.N27_3FinPiece

/-!
# Node 27.3: two passages read in one conformal chart

`View φ ℓ a α A n s₀ s₁`: on the time interval `(s₀, s₁]` the passage `a` is the image under the
chart `φ` of an arc `α` of the half-plane with a real start; its argument is the principal secant of
`α`, plus the pair lift `ℓ` of the chart, plus `n` turns. For two views in the same chart the frozen
gap at a contact from the side `e` is the difference of the offsets plus `(n_b - n_a)` periods
(`gap_iff`), and sides are read in the chart (`side_iff`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

/-- A chart of the half-plane with a pair lift. -/
structure IsChart (φ : ℂ → ℂ) (ℓ : ℂ → ℂ → ℝ) : Prop where
  inj : InjOn φ H
  cont : ContinuousOn φ H
  lift : PairLift H φ ℓ

/-- A passage read in a chart, from a real start. -/
structure View (φ : ℂ → ℂ) (ℓ : ℂ → ℂ → ℝ) (a : Passage) (α : ℝ → ℂ) (A : ℝ → ℝ → ℝ) (n : ℤ)
    (s₀ s₁ : ℝ) : Prop where
  lt : s₀ < s₁
  sub : Ioc s₀ s₁ ⊆ a.I
  cont : ContinuousOn α (Icc s₀ s₁)
  inj : InjOn α (Icc s₀ s₁)
  real : (α s₀).im = 0
  up : ∀ u ∈ Ioc s₀ s₁, α u ∈ H
  pos : ∀ u ∈ Ioc s₀ s₁, a.pos u = φ (α u)
  sec : liftedSecants (Icc s₀ s₁) α A
  start : ∀ w ∈ Ioc s₀ s₁, A s₀ w ∈ Icc 0 π
  arg : ∀ u ∈ Ioc s₀ s₁, ∀ w ∈ Ioc s₀ s₁, u < w →
    a.arg u w = A u w + ℓ (α u) (α w) + n * fullTurn

theorem isOpen_H : IsOpen (H : Set ℂ) := QuantumZipper.isOpen_H

theorem mem_H {z : ℂ} : z ∈ H ↔ 0 < z.im := Iff.rfl

variable {φ : ℂ → ℂ} {ℓ : ℂ → ℂ → ℝ} {a b : Passage} {α β : ℝ → ℂ} {A B : ℝ → ℝ → ℝ}
  {na nb : ℤ} {s₀ s s₁ t₀ t t₁ k : ℝ} {e : Side}

/-- The pair lift of a straightening read in the chart. -/
def chartLift (ℓ : ℂ → ℂ → ℝ) (φ : ℂ → ℂ) (f : Flattening) (z w : ℂ) : ℝ :=
  ℓ z w + f.L (φ z) (φ w)

theorem IsChart.comp (h : IsChart φ ℓ) {f : Flattening} (hf : PairLift univ f.F f.L) :
    PairLift H (f.F ∘ φ) (chartLift ℓ φ f) :=
  pairLift_comp h.lift h.cont hf (mapsTo_univ _ _)

theorem triangle_preconnected (K : Set ℝ) (hK : Convex ℝ K) : IsPreconnected (secantDomain K) := by
  have : Convex ℝ (secantDomain K) := by
    intro p hp q hq a b ha hb hab
    refine ⟨hK hp.1 hq.1 ha hb hab, hK hp.2.1 hq.2.1 ha hb hab, ?_⟩
    have h1 := hp.2.2
    have h2 := hq.2.2
    show a * p.1 + b * q.1 < a * p.2 + b * q.2
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_le_mul_of_nonneg_left h2.le hb]
  exact this.isPreconnected

/-- On a straightened arc the total argument is one number of turns. -/
theorem arc_const {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {U : Set ℂ} {d : ℝ} (hg : PairLift U g L)
    (hG : Straight g α s d) (hα : ContinuousOn α (Icc (s - d) (s + d)))
    (hU : MapsTo α (Icc (s - d) (s + d)) U) (hA : liftedSecants (Icc (s - d) (s + d)) α A) :
    ∃ m : ℤ, ∀ u ∈ Icc (s - d) (s + d), ∀ w ∈ Icc (s - d) (s + d), u < w →
      A u w + L (α u) (α w) = m * fullTurn := by
  set K := Icc (s - d) (s + d)
  have hne : ∀ q ∈ secantDomain K, α q.1 ≠ α q.2 := fun q hq h => by
    obtain ⟨r, hr, he⟩ := hG.diff_pos hq.1 hq.2.1 hq.2.2
    rw [h, sub_self] at he
    exact hr.ne (by exact_mod_cast he)
  have hc : ContinuousOn (fun q : ℝ × ℝ => A q.1 q.2 + L (α q.1) (α q.2)) (secantDomain K) := by
    refine hA.1.add (hg.1.comp (f := fun q : ℝ × ℝ => (α q.1, α q.2)) ?_ fun q hq =>
      ⟨hU hq.1, hU hq.2.1, hne q hq⟩)
    exact (hα.comp continuousOn_fst fun q hq => hq.1).prodMk
      (hα.comp continuousOn_snd fun q hq => hq.2.1)
  have hi : ∀ q ∈ secantDomain K, ∃ j : ℤ, A q.1 q.2 + L (α q.1) (α q.2) = j * fullTurn := by
    intro q hq
    obtain ⟨r, hr, he⟩ := hG.diff_pos hq.1 hq.2.1 hq.2.2
    have h1 := pairLift_add hg (hU hq.1) (hU hq.2.1) (hA.2 q hq)
    rw [he] at h1
    obtain ⟨j, hj⟩ := argOf_diff h1 (argOf_of_pos hr)
    exact ⟨j, by rw [← hj, sub_zero]⟩
  have h0 : ((s, s + d) : ℝ × ℝ) ∈ secantDomain K :=
    ⟨hG.mid, ⟨by linarith [hG.pos], le_rfl⟩, by simp [hG.pos]⟩
  obtain ⟨m, hm⟩ := hi _ h0
  exact ⟨m, fun u hu w hw huw => (N29_1.connected_turn_constant (triangle_preconnected K
    (convex_Icc _ _)) hc hi (x := (u, w)) ⟨hu, hw, huw⟩ h0).trans hm⟩

namespace View

theorem window (_ : View φ ℓ a α A na s₀ s₁) (hs : s ∈ Ioo s₀ s₁) :
    ∃ d₀ > 0, ∀ d ≤ d₀, Icc (s - d) (s + d) ⊆ Ioo s₀ s₁ := by
  refine ⟨min ((s - s₀) / 2) ((s₁ - s) / 2), lt_min (by linarith [hs.1]) (by linarith [hs.2]),
    fun d hd u hu => ⟨?_, ?_⟩⟩
  · linarith [hu.1, min_le_left ((s - s₀) / 2) ((s₁ - s) / 2), hs.1]
  · linarith [hu.2, min_le_right ((s - s₀) / 2) ((s₁ - s) / 2), hs.2]

theorem posCont (h : View φ ℓ a α A na s₀ s₁) (hφ : IsChart φ ℓ) :
    ContinuousOn a.pos (Ioc s₀ s₁) :=
  (hφ.cont.comp (h.cont.mono Ioc_subset_Icc_self) h.up).congr h.pos

theorem posInj (h : View φ ℓ a α A na s₀ s₁) (hφ : IsChart φ ℓ) : InjOn a.pos (Ioc s₀ s₁) := by
  intro u hu w hw he
  rw [h.pos u hu, h.pos w hw] at he
  exact h.inj (Ioc_subset_Icc_self hu) (Ioc_subset_Icc_self hw)
    (hφ.inj (h.up u hu) (h.up w hw) he)

theorem argCont (h : View φ ℓ a α A na s₀ s₁) (hφ : IsChart φ ℓ) :
    ContinuousOn (Function.uncurry a.arg) (secantDomain (Ioc s₀ s₁)) := by
  have h1 : ContinuousOn (fun q : ℝ × ℝ => A q.1 q.2 + ℓ (α q.1) (α q.2) + na * fullTurn)
      (secantDomain (Ioc s₀ s₁)) := by
    refine ((h.sec.1.mono fun q hq => ⟨Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2.1,
      hq.2.2⟩).add (hφ.lift.1.comp (f := fun q : ℝ × ℝ => (α q.1, α q.2)) ?_ ?_)).add
        continuousOn_const
    · exact (h.cont.comp continuousOn_fst fun q hq => Ioc_subset_Icc_self hq.1).prodMk
        (h.cont.comp continuousOn_snd fun q hq => Ioc_subset_Icc_self hq.2.1)
    · exact fun q hq => ⟨h.up _ hq.1, h.up _ hq.2.1, fun he => hq.2.2.ne
        (h.inj (Ioc_subset_Icc_self hq.1) (Ioc_subset_Icc_self hq.2.1) he)⟩
  exact h1.congr fun q hq => h.arg q.1 hq.1 q.2 hq.2.1 hq.2.2

theorem localArc (h : View φ ℓ a α A na s₀ s₁) (hφ : IsChart φ ℓ) (hs : s ∈ Ioo s₀ s₁) :
    a.localArc s := by
  obtain ⟨d, hd, hw⟩ := h.window hs
  have h1 : Icc (s - d) (s + d) ⊆ Ioc s₀ s₁ := (hw d le_rfl).trans Ioo_subset_Ioc_self
  refine ⟨d, hd, h1.trans h.sub, (h.posCont hφ).mono h1, (h.posInj hφ).mono h1,
    (h.argCont hφ).mono fun q hq => ⟨h1 hq.1, h1 hq.2.1, hq.2.2⟩, fun q hq => ?_⟩
  rw [h.arg _ (h1 hq.1) _ (h1 hq.2.1) hq.2.2, h.pos _ (h1 hq.1), h.pos _ (h1 hq.2.1)]
  exact argOf_add_turn (pairLift_add hφ.lift (h.up _ (h1 hq.1)) (h.up _ (h1 hq.2.1))
    (h.sec.2 q ⟨Ioc_subset_Icc_self (h1 hq.1), Ioc_subset_Icc_self (h1 hq.2.1), hq.2.2⟩)) na

theorem secant (h : View φ ℓ a α A na s₀ s₁) (hs : s ∈ Ioo s₀ s₁) :
    Secant α s₀ s fun u => A u s := by
  have hs' : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
  refine ⟨h.sec.1.comp (f := fun u : ℝ => (u, s)) (by fun_prop) fun u hu =>
    ⟨⟨hu.1, hu.2.le.trans hs'.2⟩, hs', hu.2⟩, fun u hu => ?_, h.start s ⟨hs.1, hs.2.le⟩⟩
  exact h.sec.2 (u, s) ⟨⟨hu.1, hu.2.le.trans hs'.2⟩, hs', hu.2⟩

/-- A frozen straightening of the passage is a straightening of its reading. -/
theorem straight (h : View φ ℓ a α A na s₀ s₁) (hφ : IsChart φ ℓ) (hs : s ∈ Ioo s₀ s₁)
    {f : Flattening} (hf : f.straight a s) : ∃ d₀ > 0, ∀ d, 0 < d → d ≤ d₀ →
      Icc (s - d) (s + d) ⊆ Ioo s₀ s₁ ∧ Straight f.F a.pos s d ∧ Straight (f.F ∘ φ) α s d := by
  obtain ⟨d₁, hd₁, h1⟩ := h.window hs
  obtain ⟨d₂, hd₂, h2⟩ := straight_of hf (h.localArc hφ hs)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun d hd hdd => ?_⟩
  have h3 := h1 d (hdd.trans (min_le_left _ _))
  obtain ⟨-, h4, -⟩ := h2 d hd (hdd.trans (min_le_right _ _))
  have he : ∀ u ∈ Icc (s - d) (s + d), (f.F ∘ φ) (α u) = f.F (a.pos u) := fun u hu => by
    rw [h.pos u (Ioo_subset_Ioc_self (h3 hu))]; rfl
  refine ⟨h3, h4, hd, by rw [he s h4.mid, h4.zero], fun u hu w hw huw => ?_, fun u hu => ?_⟩
  · show ((f.F ∘ φ) (α u)).re < ((f.F ∘ φ) (α w)).re
    rw [he u hu, he w hw]; exact h4.mono hu hw huw
  · rw [he u hu]; exact h4.real u hu

/-- **The frozen gap at a contact, read in the chart.** -/
theorem gap_iff (hφ : IsChart φ ℓ) (ha : View φ ℓ a α A na s₀ s₁) (hb : View φ ℓ b β B nb t₀ t₁)
    (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (h : Arrive α β s₀ s t₀ t e) {f : Flattening}
    (hf : f.straight a s) (hfs : f.fromSide e b t) (d : ℝ) :
    f.gap e a b k s t d ↔ d = b.offset - a.offset + ((nb - na : ℤ) : ℝ) * period k := by
  obtain ⟨d₀, hd₀, hS⟩ := ha.straight hφ hs hf
  obtain ⟨hw, -, hG⟩ := hS d₀ hd₀ le_rfl
  have hwI : Icc (s - d₀) (s + d₀) ⊆ Icc s₀ s₁ := hw.trans Ioo_subset_Icc_self
  have hL := hφ.comp hf.1
  obtain ⟨m, hm⟩ := arc_const hL hG (ha.cont.mono hwI)
    (fun u hu => ha.up u (Ioo_subset_Ioc_self (hw hu)))
    ⟨ha.sec.1.mono fun q hq => ⟨hwI hq.1, hwI hq.2.1, hq.2.2⟩,
      fun q hq => ha.sec.2 q ⟨hwI hq.1, hwI hq.2.1, hq.2.2⟩⟩
  -- the receiving branch
  have h1 : ∀ᶠ u in 𝓝[>] s, f.angle a s u = fullTurn * ((m + na : ℤ) : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (show s < s + d₀ by linarith)] with u hu
    have hu' : u ∈ Icc (s - d₀) (s + d₀) := ⟨by linarith [hu.1], hu.2.le⟩
    have h2 := hm s hG.mid u hu' hu.1
    have h3 := Ioo_subset_Ioc_self (hw hG.mid)
    have h4 := Ioo_subset_Ioc_self (hw hu')
    unfold Flattening.angle
    rw [ha.arg s h3 u h4 hu.1, ha.pos s h3, ha.pos u h4]
    unfold chartLift at h2
    push_cast
    linarith
  -- the incoming branch
  have h5 := corner h (ha.secant hs) (hb.secant ht) (U := H)
    (isOpen_H.mem_nhds (ha.up s ⟨hs.1, hs.2.le⟩)) hL hG.zero
    (by filter_upwards [Ioo_mem_nhdsLT (show s - d₀ < s by linarith)] with u hu
        exact hG.real u ⟨hu.1.le, by linarith [hu.2]⟩)
    (by filter_upwards [hfs.1, Ioo_mem_nhdsLT ht.1] with v hv hv'
        unfold Flattening.height at hv
        rwa [hb.pos v ⟨hv'.1, (hv'.2.trans ht.2).le⟩] at hv)
    (m := m) (by
      filter_upwards [Ioo_mem_nhdsLT (show s - d₀ < s by linarith)] with u hu
      exact hm u ⟨hu.1.le, by linarith [hu.2]⟩ s hG.mid hu.2)
  have h6 : ∀ᶠ v in 𝓝[<] t, f.angle b v t =
      Flattening.halfArg e (-f.F (b.pos v)) + fullTurn * ((m + nb : ℤ) : ℝ) := by
    filter_upwards [h5, Ioo_mem_nhdsLT ht.1] with v hv hv'
    have h7 : v ∈ Ioc t₀ t₁ := ⟨hv'.1, (hv'.2.trans ht.2).le⟩
    have h8 : t ∈ Ioc t₀ t₁ := ⟨ht.1, ht.2.le⟩
    unfold Flattening.angle
    rw [hb.arg v h7 t h8 hv'.2, hb.pos v h7, hb.pos t h8]
    unfold chartLift at hv
    simp only [Function.comp] at hv
    push_cast
    linarith
  have hft := ft_pos
  constructor
  · rintro ⟨m', n', ⟨hm', hn'⟩, rfl⟩
    obtain ⟨u, hu, hu'⟩ := (h1.and hm').exists
    obtain ⟨v, hv, hv'⟩ := (h6.and hn').exists
    have e1 : ((m + na : ℤ) : ℝ) = m' := mul_left_cancel₀ hft.ne' (hu.symm.trans hu')
    have e2 : ((m + nb : ℤ) : ℝ) = n' :=
      mul_left_cancel₀ hft.ne' (add_left_cancel (hv.symm.trans hv'))
    have e1' : m + na = m' := by exact_mod_cast e1
    have e2' : m + nb = n' := by exact_mod_cast e2
    rw [← e1', ← e2']
    congr 3
    ring
  · rintro rfl
    refine ⟨m + na, m + nb, ⟨h1, h6⟩, ?_⟩
    congr 3
    ring

/-- **Sides are read in the chart.** -/
theorem side_iff (hφ : IsChart φ ℓ) (ha : View φ ℓ a α A na s₀ s₁) (hs : s ∈ Ioo s₀ s₁)
    {f F : Flattening} (hf : f.straight a s) (hF : PairLift univ F.F F.L) {d : ℝ}
    (hFd : Straight F.F α s d) : ∀ᶠ z in 𝓝 (α s),
      (0 < (F.F z).im ↔ 0 < (f.F (φ z)).im) ∧ ((F.F z).im < 0 ↔ (f.F (φ z)).im < 0) := by
  obtain ⟨d₀, hd₀, hS⟩ := ha.straight hφ hs hf
  obtain ⟨hw, hfd, hG⟩ := hS (min d₀ d) (lt_min hd₀ hFd.pos) (min_le_left _ _)
  have hFd' := hFd.shrink (lt_min hd₀ hFd.pos) (min_le_right d₀ d)
  have hsH : H ∈ 𝓝 (α s) := isOpen_H.mem_nhds (ha.up s ⟨hs.1, hs.2.le⟩)
  refine same_side hF (hφ.comp hf.1) hsH (f.F.continuous.comp_continuousOn hφ.cont) hFd' hG
    (ha.cont.mono (hw.trans Ioo_subset_Icc_self)) ?_
  have h1 := hfd.on_arc ((ha.posCont hφ).mono (hw.trans Ioo_subset_Ioc_self))
  rw [ha.pos s ⟨hs.1, hs.2.le⟩] at h1
  filter_upwards [(hφ.cont.continuousAt hsH) h1, hsH] with z hz hzH h0
  obtain ⟨u, hu, hue⟩ := hz h0
  have hu' := Ioo_subset_Ioc_self (hw hu)
  rw [ha.pos u hu'] at hue
  rw [← hφ.inj (ha.up u hu') hzH hue]
  exact hFd'.real u hu

end View

end IGBlueprint.Lib.N27_3Fin
