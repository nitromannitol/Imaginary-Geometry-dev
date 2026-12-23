import IGBlueprint.Lib.N29_6FinCurve
import IGBlueprint.Lib.SectorSeparation

/-! A closed walk around a disk, started at the one access of a point of the
boundary. Two accesses of one point separate what lies between them from the
rest of the boundary, and this forces the order of the walk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib

/-- A function which starts and ends at its maximum and takes no value above
its minimum three times goes down, stays, and goes up. -/
theorem valley {g : ℝ → ℝ} {L m M : ℝ} (hL : 0 < L) (hg : ContinuousOn g (Icc 0 L)) (h0 : g 0 = M) (h1 : g L = M)
    (hm : ∀ x ∈ Icc 0 L, m ≤ g x) (hM : ∀ x ∈ Ioo 0 L, g x < M) (hz : ∃ x ∈ Icc 0 L, g x = m) (hmM : m < M)
    (h3 : ∀ a b c, a ∈ Ioo 0 L → c ∈ Ioo 0 L → a < b → b < c → m < g a → g a = g b → g b = g c → False) :
    ∃ θ₁ θ₂, 0 < θ₁ ∧ θ₁ ≤ θ₂ ∧ θ₂ < L ∧ StrictAntiOn g (Icc 0 θ₁) ∧ StrictMonoOn g (Icc θ₂ L) ∧
      ∀ x ∈ Icc θ₁ θ₂, g x = m := by
  have hZ : IsCompact (Icc 0 L ∩ g ⁻¹' {m}) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hne : (Icc 0 L ∩ g ⁻¹' {m}).Nonempty := by obtain ⟨x,hx,he⟩ := hz; exact ⟨x,hx,he⟩
  obtain ⟨θ₁,⟨hθ₁,e₁⟩,hl⟩ := hZ.exists_isLeast hne
  obtain ⟨θ₂,⟨hθ₂,e₂⟩,hu⟩ := hZ.exists_isGreatest hne
  change g θ₁ = m at e₁
  change g θ₂ = m at e₂
  have p1 : 0 < θ₁ := lt_of_le_of_ne hθ₁.1 fun h => by rw [←h,h0] at e₁; exact hmM.ne' e₁
  have p2 : θ₂ < L := lt_of_le_of_ne hθ₂.2 fun h => by rw [h,h1] at e₂; exact hmM.ne' e₂
  have h12 : θ₁ ≤ θ₂ := hl ⟨hθ₂,e₂⟩
  have c1 : ContinuousOn g (Icc 0 θ₁) := hg.mono (Icc_subset_Icc le_rfl hθ₁.2)
  have c2 : ContinuousOn g (Icc θ₂ L) := hg.mono (Icc_subset_Icc hθ₂.1 le_rfl)
  have i1 (τ : ℝ) (hτ : τ ∈ Ioo m M) : ∃ x ∈ Ioo 0 θ₁, g x = τ :=
    intermediate_value_Ioo' p1.le c1 (by rw [h0,e₁]; exact hτ)
  have i2 (τ : ℝ) (hτ : τ ∈ Ioo m M) : ∃ x ∈ Ioo θ₂ L, g x = τ :=
    intermediate_value_Ioo p2.le c2 (by rw [h1,e₂]; exact hτ)
  have g1 (x : ℝ) (hx : x ∈ Ico 0 θ₁) : m < g x := by
    have hxL : x ∈ Icc 0 L := ⟨hx.1,hx.2.le.trans hθ₁.2⟩
    exact lt_of_le_of_ne (hm x hxL) fun h => not_lt_of_ge (hl ⟨hxL,h.symm⟩) hx.2
  have g2 (x : ℝ) (hx : x ∈ Ioc θ₂ L) : m < g x := by
    have hxL : x ∈ Icc 0 L := ⟨hθ₂.1.trans hx.1.le,hx.2⟩
    exact lt_of_le_of_ne (hm x hxL) fun h => not_lt_of_ge (hu ⟨hxL,h.symm⟩) hx.1
  refine ⟨θ₁,θ₂,p1,h12,p2,?_,?_,fun x hx => ?_⟩
  · refine c1.strictAntiOn_of_injOn_Icc p1.le (by rw [h0,e₁]; exact hmM.le) ?_
    have key (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ θ₁) (he : g x = g y) : False := by
      have hyL : y < L := hy.trans_lt (h12.trans_lt p2)
      rcases hx.eq_or_lt with h | h
      · rw [←h,h0] at he; exact (hM y ⟨h ▸ hxy,hyL⟩).ne he.symm
      · have hgx := g1 x ⟨hx,hxy.trans_le hy⟩
        obtain ⟨z,hz,hze⟩ := i2 (g y) ⟨he ▸ hgx,hM y ⟨h.trans hxy,hyL⟩⟩
        exact h3 x y z ⟨h,hxy.trans hyL⟩ ⟨h.trans (hxy.trans_le (hy.trans (h12.trans hz.1.le))),hz.2⟩ hxy
          (hy.trans_lt (h12.trans_lt hz.1)) hgx he hze.symm
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact (key x y hx.1 h hy.2 he).elim
    · exact h
    · exact (key y x hy.1 h hx.2 he.symm).elim
  · refine c2.strictMonoOn_of_injOn_Icc p2.le (by rw [h1,e₂]; exact hmM.le) ?_
    have key (x y : ℝ) (hx : θ₂ ≤ x) (hxy : x < y) (hy : y ≤ L) (he : g x = g y) : False := by
      have hx0 : 0 < x := p1.trans_le (h12.trans hx)
      rcases hy.eq_or_lt with h | h
      · rw [h,h1] at he; exact (hM x ⟨hx0,h ▸ hxy⟩).ne he
      · have hgy := g2 y ⟨hx.trans_lt hxy,hy⟩
        obtain ⟨z,hz,hze⟩ := i1 (g x) ⟨he ▸ hgy,hM x ⟨hx0,hxy.trans h⟩⟩
        exact h3 z x y ⟨hz.1,hz.2.trans_le (hθ₁.2)⟩ ⟨hx0.trans hxy,h⟩ (hz.2.trans_le (h12.trans hx)) hxy
          (by rw [hze,he]; exact hgy) hze he
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact (key x y hx.1 h hy.2 he).elim
    · exact h
    · exact (key y x hy.1 h hx.2 he.symm).elim
  · by_contra hn
    have hx1 : θ₁ < x := lt_of_le_of_ne hx.1 fun h => hn (h ▸ e₁)
    have hx2 : x < θ₂ := lt_of_le_of_ne hx.2 fun h => hn (h ▸ e₂)
    have hxI : x ∈ Ioo 0 L := ⟨p1.trans hx1,hx2.trans p2⟩
    have hgx : g x ∈ Ioo m M := ⟨lt_of_le_of_ne (hm x ⟨hxI.1.le,hxI.2.le⟩) (Ne.symm hn),hM x hxI⟩
    obtain ⟨y,hy,hye⟩ := i1 _ hgx
    obtain ⟨z,hz,hze⟩ := i2 _ hgx
    exact h3 y x z ⟨hy.1,hy.2.trans (hx1.trans hxI.2)⟩ ⟨hxI.1.trans (hx2.trans hz.1),hz.2⟩ (hy.2.trans hx1)
      (hx2.trans hz.1) (by rw [hye]; exact hgx.1) hye hze.symm

/-- A label on a compact arc of times is continuous along the points. -/
theorem label_cont {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set ℝ} (hK : IsCompact K) {k : ℝ → X} {q : ℝ → ℝ}
    (hk : ContinuousOn k K) (hq : ContinuousOn q K) (hc : ∀ x ∈ K, ∀ y ∈ K, k x = k y → q x = q y) :
    ∃ ρ : X → ℝ, ContinuousOn ρ (k '' K) ∧ ∀ x ∈ K, ρ (k x) = q x := by
  classical
  let ρ : X → ℝ := fun y => if h : ∃ x ∈ K, k x = y then q h.choose else 0
  have hρ : ∀ x ∈ K, ρ (k x) = q x := fun x hx => by
    have h : ∃ y ∈ K, k y = k x := ⟨x,hx,rfl⟩
    simp only [ρ,dite_true,h]
    exact hc _ h.choose_spec.1 _ hx h.choose_spec.2
  refine ⟨ρ,continuousOn_iff_isClosed.2 fun C hC => ?_,hρ⟩
  refine ⟨k '' (K ∩ q ⁻¹' C),?_,?_⟩
  · have h1 : IsCompact (K ∩ q ⁻¹' C) :=
      hK.of_isClosed_subset (hq.preimage_isClosed_of_isClosed hK.isClosed hC) inter_subset_left
    exact (h1.image_of_continuousOn (hk.mono inter_subset_left)).isClosed
  · ext y
    constructor
    · rintro ⟨h1,x,hx,rfl⟩
      exact ⟨⟨x,⟨hx,by rw [mem_preimage,←hρ x hx]; exact h1⟩,rfl⟩,x,hx,rfl⟩
    · rintro ⟨⟨x,hx,rfl⟩,h2⟩
      exact ⟨by rw [mem_preimage,hρ x hx.1]; exact hx.2,h2⟩

/-- The boundary values of a disk chart, read from the one access of a tip. -/
structure Walk (φ : ℝ → Sph) (S : Set Sph) : Prop where
  cont : Continuous φ
  mem : ∀ x, φ x ∈ S
  nc : ∀ a b : ℝ, a < b → ∀ p, ¬ ∀ x ∈ Ioo a b, φ x = p
  ends : φ (2*π) = φ 0
  tip : ∀ x ∈ Ioo 0 (2*π), φ x ≠ φ 0
  sep : ∀ a b c d, a ∈ Ioo 0 (2*π) → c ∈ Ioo 0 (2*π) → d ∈ Icc 0 (2*π) → a < b → b < c → (d < a ∨ c < d) →
    φ a = φ c → φ b ≠ φ a → φ d ≠ φ a → ∀ C, IsPreconnected C → C ⊆ S → φ a ∉ C → φ b ∈ C → φ d ∉ C

namespace Walk
variable {φ : ℝ → Sph} {S : Set Sph} (h : Walk φ S)
include h

/-- The walk in the other direction. -/
theorem rev : Walk (fun x => φ (2*π-x)) S where
  cont := h.cont.comp (by fun_prop)
  mem x := h.mem _
  nc a b hab p hc := h.nc (2*π-b) (2*π-a) (by linarith) p fun x hx => by
    have := hc (2*π-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    simpa using this
  ends := by simp [h.ends]
  tip x hx := by
    simp only [sub_zero,h.ends]
    exact h.tip _ ⟨by linarith [hx.2],by linarith [hx.1]⟩
  sep a b c d ha hc hd hab hbc hdd hac hb hdn C hC hCS hpC hbC := by
    refine h.sep (2*π-c) (2*π-b) (2*π-a) (2*π-d) ⟨by linarith [hc.2],by linarith [hc.1]⟩
      ⟨by linarith [ha.2],by linarith [ha.1]⟩ ⟨by linarith [hd.2],by linarith [hd.1]⟩ (by linarith) (by linarith)
      ?_ hac.symm ?_ ?_ C hC hCS ?_ hbC
    · rcases hdd with h1 | h1
      · right; linarith
      · left; linarith
    · rw [←hac]; exact hb
    · rw [←hac]; exact hdn
    · rw [←hac]; exact hpC

theorem exists_off {a b : ℝ} (hab : a < b) (p : Sph) : ∃ x ∈ Ioo a b, φ x ≠ p := by
  have := h.nc a b hab p
  push Not at this
  exact this

/-- A point which does not cut the boundary has one access. -/
theorem one {p : Sph} {A : Set Sph} (hA : IsPreconnected A) (hAS : A ⊆ S) (hpA : p ∉ A)
    (hc : ∀ y ∈ S, y ≠ p → y ∈ A) {a b : ℝ} (ha : a ∈ Ioo 0 (2*π)) (hb : b ∈ Ioo 0 (2*π)) (hab : a < b) (h1 : φ a = p)
    (h2 : φ b = p) : False := by
  obtain ⟨x,hx,hxp⟩ := h.exists_off hab p
  have h0 : φ 0 ≠ p := fun h0 => h.tip a ha (h1.trans h0.symm)
  exact h.sep a x b 0 ha hb ⟨le_rfl,by positivity⟩ hx.1 hx.2 (Or.inl ha.1) (h1.trans h2.symm) (h1 ▸ hxp) (h1 ▸ h0) A hA hAS
    (h1 ▸ hpA) (hc _ (h.mem _) hxp) (hc _ (h.mem _) h0)

/-- A point which cuts the boundary into two pieces has at most two accesses. -/
theorem two {p : Sph} {A B : Set Sph} (hA : IsPreconnected A) (hB : IsPreconnected B) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hpA : p ∉ A) (hpB : p ∉ B) (hc : ∀ y ∈ S, y ≠ p → y ∈ A ∨ y ∈ B) {a b c : ℝ} (ha : a ∈ Ioo 0 (2*π))
    (hc' : c ∈ Ioo 0 (2*π)) (hab : a < b) (hbc : b < c) (h1 : φ a = p) (h2 : φ b = p) (h3 : φ c = p) : False := by
  obtain ⟨x,hx,hxp⟩ := h.exists_off hab p
  obtain ⟨y,hy,hyp⟩ := h.exists_off hbc p
  have hb : b ∈ Ioo 0 (2*π) := ⟨ha.1.trans hab,hbc.trans hc'.2⟩
  have h0 : φ 0 ≠ p := fun h0 => h.tip a ha (h1.trans h0.symm)
  have z0 : (0 : ℝ) ∈ Icc 0 (2*π) := ⟨le_rfl,by positivity⟩
  have key (C : Set Sph) (hC : IsPreconnected C) (hCS : C ⊆ S) (hpC : p ∉ C) :
      (φ x ∈ C → φ y ∉ C) ∧ (φ x ∈ C → φ 0 ∉ C) ∧ (φ y ∈ C → φ 0 ∉ C) := by
    refine ⟨?_,?_,?_⟩
    · exact h.sep a x b y ha hb ⟨(hb.1.trans hy.1).le,(hy.2.trans hc'.2).le⟩ hx.1 hx.2 (Or.inr hy.1) (h1.trans h2.symm)
        (h1 ▸ hxp) (h1 ▸ hyp) C hC hCS (h1 ▸ hpC)
    · exact h.sep a x b 0 ha hb z0 hx.1 hx.2 (Or.inl ha.1) (h1.trans h2.symm) (h1 ▸ hxp) (h1 ▸ h0) C hC hCS (h1 ▸ hpC)
    · exact h.sep b y c 0 hb hc' z0 hy.1 hy.2 (Or.inl hb.1) (h2.trans h3.symm) (h2 ▸ hyp) (h2 ▸ h0) C hC hCS (h2 ▸ hpC)
  have kA := key A hA hAS hpA
  have kB := key B hB hBS hpB
  have cx := hc _ (h.mem x) hxp
  have cy := hc _ (h.mem y) hyp
  have c0 := hc _ (h.mem 0) h0
  tauto

end Walk

end IGBlueprint.Lib.N77_2Fin
