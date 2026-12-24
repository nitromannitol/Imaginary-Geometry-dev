import IGBlueprint.Lib.N11_4TgcCum
import IGBlueprint.Lib.N11_4TgcLan

/-! # The comparison of two alternative chords, with plain hypotheses (node 11.4)

`a`, `a'` are the alternative chords, `d`, `d'` the chords. `W` is the open window in which `a` and `a'` are compared directly; off closed parts of `W`
the regions of `a` and `d`, and of `a'` and `d'`, are the same, and common accesses are on the same side (`Mid`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

variable {a b c d d' : ChordData}

/-- `a` and `d` are the same off the set `C`: the same region, and off `K` common accesses are on the same side. -/
structure Mid (a d : ChordData) (C K : Set Sph) : Prop where
  region : a.region \ C = d.region \ C
  side : ∀ (s s' : Side) (u v : ℝ), u ∈ s.ray → v ∈ s'.ray → a.f (realPt u) ∉ C → a.f (realPt u) ∉ K → d.f (realPt v) = a.f (realPt u) → s = s'

theorem Meets.trans {u v w : Sph} (h : Meets a b u v) (k : Meets b c v w) : Meets a c u w := by
  have t1 : Tendsto (InverseOn b.f half ∘ a.f) (𝓝[half] u) (𝓝[half] v) := tendsto_nhdsWithin_iff.2 ⟨h.2, h.1.mono fun z hz => (inv_mem hz).1⟩
  refine ⟨?_, (k.2.comp t1).congr' ?_⟩
  · filter_upwards [h.1, t1.eventually k.1] with z hz h1
    have h1 : b.f (InverseOn b.f half (a.f z)) ∈ c.region := h1
    rwa [(inv_mem hz).2] at h1
  · filter_upwards [h.1] with z hz
    show InverseOn c.f half (b.f (InverseOn b.f half (a.f z))) = InverseOn c.f half (a.f z)
    rw [(inv_mem hz).2]

/-- An access with the same region near it, from the clause of `agrees`. -/
theorem meets_of_match (ha : a.good) {O : Region} (hO : IsOpen O) (hr : a.region ∩ O = b.region ∩ O) {u v : Sph} (hu : u ∈ closure half) (hz : a.f u ∈ O)
    (h : Tendsto (InverseOn b.f half ∘ a.f) (𝓝[half] u) (𝓝 v)) : Meets a b u v := by
  refine ⟨?_, h⟩
  have h1 : Tendsto a.f (𝓝[half] u) (𝓝 (a.f u)) := (ha.2.1.2 _ hu).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  filter_upwards [h1 (hO.mem_nhds hz), eventually_mem_nhdsWithin] with z h2 h3
  exact (hr.subset ⟨⟨z, h3, rfl⟩, h2⟩).1

theorem ray_ne {s : Side} {x : ℝ} (hx : x ∈ s.ray) : realPt x ≠ pt 0 := fun k => by
  rw [N11_4Rtw.zero_real] at k
  have : x = 0 := Complex.ofReal_injective (OnePoint.coe_injective k)
  subst this
  cases s <;> simp [Side.ray, Side.sign] at hx

theorem ray_one {s s' : Side} {x : ℝ} (h : x ∈ s.ray) (h' : x ∈ s'.ray) : s = s' := by
  cases s <;> cases s' <;> simp [Side.ray, Side.sign] at h h' ⊢ <;> linarith

theorem real_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := Complex.ofReal_injective (OnePoint.coe_injective h)

/-- A boundary point which does not see the tip or the goal is on a side. -/
theorem on_side {u : Sph} (hu : u ∈ closure half \ half) (h0 : a.f u ≠ a.launch) (h1 : a.f u ≠ a.goal) : ∃ (s : Side) (x : ℝ), x ∈ s.ray ∧ u = realPt x := by
  rcases N11_4F.boundary_cases hu.1 hu.2 with h | h | ⟨s, y, hy, h⟩
  · exact absurd (h ▸ rfl) h0
  · exact absurd (h ▸ rfl) h1
  · exact ⟨s, y, hy, h⟩

/-- **The comparison**, one way. -/
theorem compare {a' : ChordData} (ha : a.good) (ha' : a'.good) (hd : d.good) (hd' : d'.good) {W Z : Region} (hWo : IsOpen W) (hZ : IsOpen Z)
    {C C' C₃ K : Set Sph} (hC : IsClosed C) (hC' : IsClosed C') (hC₃ : IsClosed C₃) (sC : C ⊆ W) (sC' : C' ⊆ W) (sC₃ : C₃ ⊆ W)
    (m : Mid a d C K) (m' : Mid a' d' C' K) (hW : a.region ∩ W = a'.region ∩ W) (ag : d.agrees d' Z)
    (l : a.launch = a'.launch) (g : a.goal = a'.goal) (ld : d.launch = a.launch) (gd : d.goal = a.goal) (ld' : d'.launch = a.launch) (gd' : d'.goal = a.goal)
    (lW : a.launch ∈ W) (gW : a.goal ∈ W) (t1 : Sees a a.launch (pt 0)) (t2 : Sees a a.goal pole) (t1' : Sees a' a'.launch (pt 0)) (t2' : Sees a' a'.goal pole)
    (side : ∀ (s s' : Side) (u v : ℝ), u ∈ s.ray → v ∈ s'.ray → a.f (realPt u) ∈ W → a'.f (realPt v) = a.f (realPt u) → Meets a a' (realPt u) (realPt v) → s = s')
    (low : ∀ (s s' : Side) (u v : ℝ), u ∈ s.ray → v ∈ s'.ray → a.f (realPt u) ∈ K → a'.f (realPt v) = a.f (realPt u) → Meets a a' (realPt u) (realPt v) →
      Meets a' a (realPt v) (realPt u) → s = s')
    {G G' : Side → ℝ → ℝ} {F F' : Finset ℝ} (hG : ∀ s r, 0 ≤ r → r ∉ F → G s r = a.w.cum s r) (hG' : ∀ s r, 0 ≤ r → r ∉ F' → G' s r = a'.w.cum s r)
    (hGG : ∀ (s : Side) (u v : ℝ), u ∈ s.ray → v ∈ s.ray → a'.f (realPt v) = a.f (realPt u) → (a.f (realPt u) ∈ W ∨ a.f (realPt u) ∉ C ∪ C' ∪ C₃) →
      G s |u| = G' s |v|) :
    a.region ∩ Z = a'.region ∩ Z ∧ ∀ u ∈ closure half \ half, a.f u ∈ Z → a.matchesAt a' u := by
  have ml : ∀ p, p ∉ C → (p ∈ a.region ↔ p ∈ d.region) := fun p hp =>
    ⟨fun h => (m.region.subset ⟨h, hp⟩).1, fun h => (m.region.symm.subset ⟨h, hp⟩).1⟩
  have ml' : ∀ p, p ∉ C' → (p ∈ a'.region ↔ p ∈ d'.region) := fun p hp =>
    ⟨fun h => (m'.region.subset ⟨h, hp⟩).1, fun h => (m'.region.symm.subset ⟨h, hp⟩).1⟩
  have md : ∀ p, p ∈ Z → (p ∈ d.region ↔ p ∈ d'.region) := fun p hp => ⟨fun h => (ag.1.subset ⟨h, hp⟩).1, fun h => (ag.1.symm.subset ⟨h, hp⟩).1⟩
  set O : Region := Z ∩ (C ∪ C' ∪ C₃)ᶜ with hOdef
  have hO : IsOpen O := hZ.inter ((hC.union hC').union hC₃).isOpen_compl
  have oC : ∀ p ∈ O, p ∉ C := fun p hp k => hp.2 (Or.inl (Or.inl k))
  have oC' : ∀ p ∈ O, p ∉ C' := fun p hp k => hp.2 (Or.inl (Or.inr k))
  have ext : ∀ {P Q : Set Sph}, (∀ p ∈ O, p ∈ P ↔ p ∈ Q) → P ∩ O = Q ∩ O := fun h => by
    ext p; exact ⟨fun k => ⟨(h p k.2).1 k.1, k.2⟩, fun k => ⟨(h p k.2).2 k.1, k.2⟩⟩
  have r1 : a.region ∩ O = d.region ∩ O := ext fun p hp => ml p (oC p hp)
  have r2 : d'.region ∩ O = a'.region ∩ O := ext fun p hp => (ml' p (oC' p hp)).symm
  have r3 : a.region ∩ O = a'.region ∩ O := ext fun p hp => (ml p (oC p hp)).trans ((md p hp.1).trans (ml' p (oC' p hp)).symm)
  have mO : ∀ p ∈ Z, p ∉ W → p ∈ O := fun p hp k => ⟨hp, by rintro ((h | h) | h); exacts [k (sC h), k (sC' h), k (sC₃ h)]⟩
  have gl : ∀ x : ℝ, a.f (realPt x) ≠ a'.f pole := fun x k => by
    have k : a.f (realPt x) = a.goal := k.trans g.symm
    exact OnePoint.coe_ne_infty _ (t2 _ (N7_3Fin.realPt_mem x) k)
  refine ⟨?_, fun u hu hz => ?_⟩
  · ext p
    refine and_congr_left fun hp => ?_
    by_cases k : p ∈ W
    · exact ⟨fun h => (hW.subset ⟨h, k⟩).1, fun h => (hW.symm.subset ⟨h, k⟩).1⟩
    · have := mO p hp k
      exact ⟨fun h => (r3.subset ⟨h, this⟩).1, fun h => (r3.symm.subset ⟨h, this⟩).1⟩
  by_cases u0 : a.f u = a.launch
  · have e : u = pt 0 := t1 u hu.1 u0
    subst e
    have h := meets_end ha ha' hWo hW hu (u0 ▸ lW) (by rw [u0, l]; exact t1')
    exact ⟨pt 0, bdry_zero, l, Or.inr (Or.inl ⟨rfl, rfl⟩), h.2⟩
  by_cases u1 : a.f u = a.goal
  · have e : u = pole := t2 u hu.1 u1
    subst e
    have h := meets_end ha ha' hWo hW hu (u1 ▸ gW) (by rw [u1, g]; exact t2')
    exact ⟨pole, bdry_pole, g, Or.inl ⟨rfl, rfl⟩, h.2⟩
  obtain ⟨s, x, hx, rfl⟩ := on_side hu u0 u1
  -- the partner, its side and its reading, over an open set in which the regions agree
  have fin : ∀ O' : Region, IsOpen O' → a.region ∩ O' = a'.region ∩ O' → a.f (realPt x) ∈ O' → (∀ p ∈ O', p ∈ W ∨ p ∉ C ∪ C' ∪ C₃) →
      (∀ (s' : Side) (y : ℝ), y ∈ s'.ray → a'.f (realPt y) = a.f (realPt x) → Meets a a' (realPt x) (realPt y) → s = s') → a.matchesAt a' (realPt x) := by
    intro O' hO' hr hz' hs hsd
    obtain ⟨v, hv, e, h⟩ := partner ha ha' hO' hr hu hz'
    obtain ⟨s', y, hy, rfl⟩ := on_side hv (by rw [e, ← l]; exact u0) (by rw [e, ← g]; exact u1)
    obtain rfl := hsd s' y hy e h
    refine ⟨realPt y, hv, e.symm, Or.inr (Or.inr ⟨s, x, hx, y, hy, rfl, rfl, ?_⟩), h.2⟩
    exact cum_eq ha ha' hO' hr gl hx hy hz' h (hG s) (hG' s) fun x' hx' y' hy' e' h' => hGG s x' y' hx' hy' e' (hs _ h')
  by_cases k : a.f (realPt x) ∈ W
  · exact fin W hWo hW k (fun p hp => Or.inl hp) fun s' y hy e h => side s s' x y hx hy k e h
  have pO := mO _ hz k
  refine fin O hO r3 pO (fun p hp => Or.inr hp.2) fun s' y hy e h => ?_
  by_cases kK : a.f (realPt x) ∈ K
  · obtain ⟨w, -, -, hw⟩ := partner ha' ha hO r3.symm (bdry_real y) (by rw [e]; exact pO)
    rw [h.back ha hu.1 hw] at hw
    exact low s s' x y hx hy kK e h hw
  -- the way through the chords
  obtain ⟨u₁, hu₁, e₁, h₁⟩ := partner ha hd hO r1 hu pO
  obtain ⟨s₁, x₁, hx₁, rfl⟩ := on_side hu₁ (by rw [e₁, ld]; exact u0) (by rw [e₁, gd]; exact u1)
  obtain rfl := m.side s s₁ x x₁ hx hx₁ (oC _ pO) kK e₁
  obtain ⟨v₁, hv₁, e₂, sr, h₂⟩ := ag.2.1 _ hu₁ (by rw [e₁]; exact hz)
  have h₂ := meets_of_match hd hZ ag.1 hu₁.1 (by rw [e₁]; exact hz) h₂
  have e₃ : d'.f v₁ = a.f (realPt x) := e₂.symm.trans e₁
  obtain ⟨s₂, x₂, hx₂, rfl⟩ := on_side hv₁ (by rw [e₃, ld']; exact u0) (by rw [e₃, gd']; exact u1)
  have ss : s = s₂ := by
    rcases sr with ⟨-, k'⟩ | ⟨-, k'⟩ | ⟨s₃, z, hz₃, w, hw, k1, k2, -⟩
    · exact absurd k' (OnePoint.coe_ne_infty _)
    · exact absurd k' (ray_ne hx₂)
    · rw [real_inj k1] at hx₁
      rw [real_inj k2] at hx₂
      exact (ray_one hx₁ hz₃).trans (ray_one hw hx₂)
  obtain ⟨v₂, hv₂, e₄, h₃⟩ := partner hd' ha' hO r2 hv₁ (by rw [e₃]; exact pO)
  have ev : v₂ = realPt y := (((h₁.trans h₂).trans h₃)).unique hu.1 h
  subst ev
  obtain ⟨w, hw, e₅, h₄⟩ := partner ha' hd' hO r2.symm hv₂ (by rw [e]; exact pO)
  have ew : w = realPt x₂ := h₃.back hd' hv₁.1 h₄
  subst ew
  exact ss.trans (m'.side s' s₂ y x₂ hy hx₂ (by rw [e]; exact oC' _ pO) (by rw [e]; exact kK) e₅).symm

end IGBlueprint.Lib.N11_4Tgc
