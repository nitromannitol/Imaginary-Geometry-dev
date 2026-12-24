import IGBlueprint.Lib.N11_4SqiSeg
import IGBlueprint.Lib.N16_1FinMob

/-! # Node 11.4, the chart of a face: the four corners

`piv`: the change of the line which takes the pole to a point `m`. `core`: over `Y < Y₀ < X₀` lie two points of a strand of `b`, the first closer to `N`, and one
of a strand of `a`. So over `[Y₀, X₀]` lies `C` with its turns between the two ends of the strands (`seg` with `N` and `C` exchanged). A point of that part goes to
the pole, and `seg` for the other interval gives the rest. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

variable {N C : Set Sph} {a b : ℝ → Sph} {O : Region} {f : SphereMap}

theorem piv (hf : Extended f half O) (m : ℝ) : ∃ k : SphereMap, Extended k half O ∧ k pole = f (realPt m) ∧ ∀ r : ℝ, r ≠ 0 → k (realPt r) = f (realPt (m - r⁻¹)) := by
  refine ⟨_, N16_1Fin.mob_exchange.pre ((N16_1Fin.mob_translate m).pre hf), ?_, fun r hr => ?_⟩
  · show f (translate m (exchange pole)) = _
    have e : exchange pole = pt 0 := N6_3.exchange_pole
    rw [e, N16_1Fin.translate_pt, zero_add]; rfl
  · show f (translate m (exchange (realPt r))) = _
    rw [DefectA03.exchange_realPt hr]
    show f (pt (((-r⁻¹ : ℝ) : ℂ) + (m : ℂ))) = f (pt ((m - r⁻¹ : ℝ) : ℂ))
    congr 2
    push_cast; ring

/-- The change of the line takes `(m - x)⁻¹` to `x`. -/
theorem piv_at {k : SphereMap} {m : ℝ} (hk : ∀ r : ℝ, r ≠ 0 → k (realPt r) = f (realPt (m - r⁻¹))) {x : ℝ} (hx : x ≠ m) : k (realPt (m - x)⁻¹) = f (realPt x) := by
  rw [hk _ (inv_ne_zero (sub_ne_zero.2 hx.symm)), inv_inv, sub_sub_cancel]

namespace Cfg
variable (G : Cfg N C a b)
include G

/-- A strand along an interval of the line. -/
theorem strand (hO : IsComp (cut N C a b)ᶜ O) (hf : Extended f half O) {s₀ s₁ : ℝ} (ha : St N C a s₀ s₁) {p q x x' r r' : ℝ}
    (h : ∀ z ∈ Ioo p q, f (realPt z) ∈ a '' Ioo s₀ s₁) (hx : x ∈ Ioo p q) (hx' : x' ∈ Ioo p q) (hxx : x < x') (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (e : f (realPt x) = a r) (e' : f (realPt x') = a r') :
    ∃ α : ℝ → ℝ, MapsTo α (Ioo p q) (Ioo s₀ s₁) ∧ (∀ z ∈ Ioo p q, f (realPt z) = a (α z)) ∧
      (r' < r → StrictAntiOn α (Ioo p q)) ∧ (r < r' → StrictMonoOn α (Ioo p q)) := by
  have hI : Icc s₀ s₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.lo ha.hi
  have hg : ContinuousOn (fun z : ℝ => f (realPt z)) (Ioo p q) :=
    hf.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun z _ => line_mem z
  obtain ⟨α, h1, h2, h3⟩ := param (g := fun z : ℝ => f (realPt z)) (hx.1.trans hx.2) hg (fun z hz z' _ k => by
    obtain ⟨w, hw, hw'⟩ := h z hz
    exact (G.once hO hf (hI (Ioo_subset_Icc_self hw)) (ha.off w hw) hw'.symm ((show f (realPt z') = f (realPt z) from k.symm).trans hw'.symm)).symm)
    (G.ac.mono hI) (G.ai.mono hI) h
  have k1 : α x = r := G.ai (hI (Ioo_subset_Icc_self (h1 hx))) hr ((h2 x hx).symm.trans e)
  have k2 : α x' = r' := G.ai (hI (Ioo_subset_Icc_self (h1 hx'))) hr' ((h2 x' hx').symm.trans e')
  refine ⟨α, h1, h2, fun k => h3.resolve_left fun k3 => ?_, fun k => h3.resolve_right fun k3 => ?_⟩
  · have := k3 hx hx' hxx; rw [k1, k2] at this; exact lt_asymm k this
  · have := k3 hx hx' hxx; rw [k1, k2] at this; exact lt_asymm k this

/-- **The four corners.** -/
theorem core (hO : IsComp (cut N C a b)ᶜ O) (hf : Extended f half O) {s₀ s₁ s t₀ t₁ t t' : ℝ} (ha : St N C a s₀ s₁) (hb : St N C b t₀ t₁)
    (hs : s ∈ Ioo s₀ s₁) (ht : t ∈ Ioo t₀ t₁) (ht' : t' ∈ Ioo t t₁) (hne : a s₁ ≠ b t₁) {Y Y₀ X₀ : ℝ} (hY : Y < Y₀) (hX : Y₀ < X₀)
    (e1 : f (realPt Y) = b t) (e2 : f (realPt Y₀) = b t') (e3 : f (realPt X₀) = a s) :
    ∃ (k : SphereMap) (p₁ q₁ q₂ p₂ : ℝ), Extended k half O ∧ p₁ < q₁ ∧ q₁ ≤ q₂ ∧ q₂ < p₂ ∧
      (∀ r ∈ Icc q₁ q₂, k (realPt r) ∈ N ∪ tr N C a ∪ tr N C b) ∧ (∀ r : ℝ, r ≤ p₁ ∨ p₂ ≤ r → k (realPt r) ∈ C ∪ tr C N a ∪ tr C N b) ∧
      k pole ∈ C ∪ tr C N a ∪ tr C N b ∧
      (∃ α : ℝ → ℝ, StrictAntiOn α (Ioo p₁ q₁) ∧ MapsTo α (Ioo p₁ q₁) (Ioo s₀ s₁) ∧ ∀ r ∈ Ioo p₁ q₁, k (realPt r) = a (α r)) ∧
      ∃ β : ℝ → ℝ, StrictMonoOn β (Ioo q₂ p₂) ∧ MapsTo β (Ioo q₂ p₂) (Ioo t₀ t₁) ∧ ∀ r ∈ Ioo q₂ p₂, k (realPt r) = b (β r) := by
  have bk : ∀ (c : ℝ → Sph) (r : ℝ), back c (1 - r) = c r := fun c r => by simp [back]
  have ht2 : t' ∈ Ioo t₀ t₁ := ⟨ht.1.trans ht'.1, ht'.2⟩
  have Ia : Icc s₀ s₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.lo ha.hi
  have Ib : Icc t₀ t₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hb.lo hb.hi
  have hO' : IsComp (cut N C b a)ᶜ O := cut_swap (N := N) ▸ hO
  -- the part at `C`
  obtain ⟨P₂, P₁, j1, j2, j3, j4, j5, j6, j7, j8⟩ := G.swap.flip.seg (cut_flip (N := N) ▸ hO') hf hb.flip ha.flip (s := 1 - t') (s' := 1 - t) (t := 1 - s)
    ⟨by linarith [ht2.2], by linarith [ht2.1]⟩ ⟨by linarith [ht'.1], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩ hY hX
    (e1.trans (bk b t).symm) (e2.trans (bk b t').symm) (e3.trans (bk a s).symm)
  rw [bk] at j4 j5
  have hP : P₂ < P₁ := j2.lt_of_ne fun e => hne (j5.symm.trans (e ▸ j4))
  have j6' : ∀ z ∈ Ico Y₀ P₂, f (realPt z) ∈ b '' Ico t' t₁ := fun z hz => by
    obtain ⟨r, hr, e⟩ := j6 z hz
    exact ⟨1 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, e⟩
  have j7' : ∀ z ∈ Ioc P₁ X₀, f (realPt z) ∈ a '' Ico s s₁ := fun z hz => by
    obtain ⟨r, hr, e⟩ := j7 z hz
    exact ⟨1 - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, e⟩
  have j8' : ∀ z ∈ Icc P₂ P₁, f (realPt z) ∈ C ∪ tr C N a ∪ tr C N b := fun z hz => by
    have := j8 z hz
    rwa [tr_back, tr_back, union_right_comm] at this
  clear j6 j7 j8
  obtain ⟨M, hM1, hM2⟩ := exists_between hP
  obtain ⟨k, hk, hkp, hkr⟩ := piv hf M
  obtain ⟨p₁, hp₁⟩ : ∃ p, p = -(P₁ - M)⁻¹ := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ : ∃ p, p = -(X₀ - M)⁻¹ := ⟨_, rfl⟩
  obtain ⟨y₀, hy₀⟩ : ∃ p, p = (M - Y₀)⁻¹ := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p, p = (M - P₂)⁻¹ := ⟨_, rfl⟩
  have d1 : 0 < P₁ - M := by linarith
  have d2 : 0 < X₀ - M := by linarith
  have d3 : 0 < M - Y₀ := by linarith
  have d4 : 0 < M - P₂ := by linarith
  have o1 : p₁ < x₀ := by rw [hp₁, hx₀]; exact neg_lt_neg (inv_strictAnti₀ d1 (by linarith))
  have o2 : x₀ < 0 := by rw [hx₀]; exact neg_lt_zero.2 (inv_pos.2 d2)
  have o3 : 0 < y₀ := by rw [hy₀]; exact inv_pos.2 d3
  have o4 : y₀ < p₂ := by rw [hy₀, hp₂]; exact inv_strictAnti₀ d4 (by linarith)
  have L : ∀ z ∈ Ioc p₁ x₀, k (realPt z) ∈ a '' Ico s s₁ := fun z hz => by
    have h0 : 0 < -z := by linarith [hz.2]
    rw [hkr z (by linarith)]
    refine j7' _ ⟨?_, ?_⟩
    · have := (lt_inv_comm₀ h0 d1).1 (by linarith [hz.1]); rw [inv_neg] at this; linarith
    · have := (inv_le_comm₀ d2 h0).1 (by linarith [hz.2]); rw [inv_neg] at this; linarith
  have R : ∀ z ∈ Ico y₀ p₂, k (realPt z) ∈ b '' Ico t' t₁ := fun z hz => by
    have h0 : 0 < z := o3.trans_le hz.1
    rw [hkr z h0.ne']
    refine j6' _ ⟨?_, ?_⟩
    · have := (inv_le_comm₀ d3 h0).1 (by linarith [hz.1]); linarith
    · have := (lt_inv_comm₀ h0 d4).1 (by linarith [hz.2]); linarith
  have ex : k (realPt x₀) = a s := by
    have h : x₀ = (M - X₀)⁻¹ := by rw [hx₀, ← inv_neg, neg_sub]
    rw [h, piv_at hkr (by linarith : X₀ ≠ M), e3]
  have ey : k (realPt y₀) = b t' := by rw [hy₀, piv_at hkr (by linarith : Y₀ ≠ M), e2]
  -- one more point on each side
  obtain ⟨x', hx1, hx2⟩ := exists_between o1
  obtain ⟨y', hy1, hy2⟩ := exists_between o4
  obtain ⟨r, hr, er⟩ := L x' ⟨hx1, hx2.le⟩
  obtain ⟨r', hr', er'⟩ := R y' ⟨hy1.le, hy2⟩
  have hsr : s < r := hr.1.lt_of_ne fun e => hx2.ne (G.once hO hk (Ia (Ioo_subset_Icc_self hs)) (ha.off s hs) ex (e ▸ er.symm))
  have htr : t' < r' := hr'.1.lt_of_ne fun e => hy1.ne' (G.swap.once hO' hk (Ib (Ioo_subset_Icc_self ht2)) (hb.off t' ht2) ey (e ▸ er'.symm))
  obtain ⟨q₁, q₂, l1, l2, l3, -, -, l6, l7, l8⟩ := G.seg hO hk ha hb hs ⟨hsr, hr.2⟩ ht2 hx2 (o2.trans o3) er.symm ex ey
  obtain ⟨α, a1, a2, a3, -⟩ := G.strand hO hk ha (p := p₁) (q := q₁) (fun z hz => by
    rcases le_total z x₀ with h | h
    · exact image_mono (Ico_subset_Ioo_left hs.1) (L z ⟨hz.1, h⟩)
    · exact image_mono (Ioc_subset_Ioo_right hs.2) (l6 z ⟨h, hz.2⟩)) ⟨hx1, hx2.trans l1⟩ ⟨o1, l1⟩ hx2
    (Ia ⟨hs.1.le.trans hr.1, hr.2.le⟩) (Ia (Ioo_subset_Icc_self hs)) er.symm ex
  obtain ⟨β, b1, b2, -, b3⟩ := G.swap.strand hO' hk hb (p := q₂) (q := p₂) (fun z hz => by
    rcases le_total y₀ z with h | h
    · exact image_mono (Ico_subset_Ioo_left ht2.1) (R z ⟨h, hz.2⟩)
    · exact image_mono (Ioc_subset_Ioo_right ht2.2) (l7 z ⟨hz.1, h⟩)) ⟨l3, o4⟩ ⟨l3.trans hy1, hy2⟩ hy1
    (Ib (Ioo_subset_Icc_self ht2)) (Ib ⟨ht2.1.le.trans hr'.1, hr'.2.le⟩) ey er'.symm
  refine ⟨k, p₁, q₁, q₂, p₂, hk, o1.trans l1, l2, l3.trans o4, l8, fun z hz => ?_, hkp ▸ j8' M ⟨hM1.le, hM2.le⟩, ⟨α, a3 hsr, a1, a2⟩, β, b3 htr, b1, b2⟩
  rcases hz with hz | hz
  · have h0 : 0 < -z := by linarith
    have g1 : 0 < (-z)⁻¹ := inv_pos.2 h0
    rw [hkr z (by linarith)]
    have := (inv_le_comm₀ d1 h0).1 (by linarith)
    rw [inv_neg] at this g1
    exact j8' _ ⟨by linarith, by linarith⟩
  · have h0 : 0 < z := (o3.trans o4).trans_le hz
    have g1 : 0 < z⁻¹ := inv_pos.2 h0
    rw [hkr z h0.ne']
    have := (inv_le_comm₀ d4 h0).1 (by linarith)
    exact j8' _ ⟨by linarith, by linarith⟩

end Cfg

end IGBlueprint.Lib.N11_4Sqi
