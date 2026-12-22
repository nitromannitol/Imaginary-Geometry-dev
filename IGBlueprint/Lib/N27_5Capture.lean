import IGBlueprint.Lib.N27_5FixList
import IGBlueprint.Lib.N27_5DrawRows
import IGBlueprint.Lib.N27_5AllPairs
import IGBlueprint.Lib.N27_5Realize
import IGBlueprint.Lib.N27_5HitBanks
import IGBlueprint.Lib.N27_5TwoDisks
import IGBlueprint.Lib.N27_5_ExtendRead
import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N2_3Restrict
import LQGMetric.Field.StandardBorelRange

/-! 27.5, capture: a common auxiliary draw, and the copy of every fresh
marked meeting of two views with equal reads. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

variable {Ω : Type} [MeasurableSpace Ω]

variable {k : ℝ} {T : GatePair → Set HField} {R : Test}

theorem commonDraw (hk : flowing k) (hr : Sites k R) (hB : Banks k) (ho : Ordinary k T)
    (P : Measure Ω) (hp : IsProbabilityMeasure P) {O D U : Window}
    (hD : Disk D) (hU : Disk U) (hDU : insideCompactly D U)
    (hUO : insideCompactly U O) (hDO : insideCompactly D O)
    (a b : View Ω) (ha : a.valid P k O) (hb : b.valid P k O)
    (hs : Signals R P O a) (ht : Signals R P O b) (m n : ℤ) :
    ∀ᵐ x ∂P, a.read O x = b.read O x →
      ∃ z θ f y, restrictField D f = restrictField D (a.read O x) ∧
        ReadAll k T D U z θ f y ∧ ReadyOn k D U O z θ 0 a m x y ∧
        ReadyOn k D U O z θ 1 b n x y := by
  have hUa : LQGMetric.ZBAdmissible U := by
    obtain ⟨w₀, ρ, -, hball⟩ := hU
    exact LQGMetric.zbAdmissible_of_isBounded
      (show Bornology.IsBounded (points U) by rw [hball]; exact Metric.isBounded_ball)
  haveI : IsProbabilityMeasure (diskLaw0 U) :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hUa (locallyIntegrableOn_const 0)
  have hsub : D ≤ U := fun w h => hDU.2 (subset_closure h)
  obtain ⟨wa, hwa, hRa, hac, hlistA⟩ := fixList hk hr P hp O D U hD hU hDU hUO a ha m
  obtain ⟨wb, hwb, -, -, hlistB⟩ := fixList hk hr P hp O D U hD hU hDU hUO b hb n
  set z : List2 := ![wa, wb] with hzdef
  have hz : ∀ i, denseList U (z i) := by
    intro i
    fin_cases i
    · exact hwa
    · exact hwb
  set θ : Fin 2 → ℝ := ![(a.θ * a.p.σ + (m : ℝ) * a.p.r) / chi k,
    (b.θ * b.p.σ + (n : ℝ) * b.p.r) / chi k] with hθdef
  have hchi : chi k ≠ 0 := (chi_pos' hk).ne'
  obtain ⟨μ, Q, he⟩ := drawRows hk U hU z hz θ
  haveI : IsMarkovKernel Q := he.2.1
  obtain ⟨A₀, B₀, hA₀, hB₀, h₀⟩ := hitBanks hk hB P hp hD hU hDU hUO a ha m he 0
  obtain ⟨A₁, B₁, hA₁, hB₁, h₁⟩ := hitBanks hk hB P hp hD hU hDU hUO b hb n he 1
  let G : Fld U → Prop := fun f =>
    (∀ᵐ y ∂Q f, ReadAll k T D U z θ f y ∧ (f, y) ∈ B₀ ∧ (f, y) ∈ B₁) ∧
    (∀ c : Passage, ContinuousOn c.pos c.I → -c.offset = θ 0 * chi k →
      ∀ᵐ y ∂Q f, ∀ s, OnList R (restrictField D f) c s (z 0) → Appears D U (z 0) y 0 c s) ∧
    (∀ c : Passage, ContinuousOn c.pos c.I → -c.offset = θ 1 * chi k →
      ∀ᵐ y ∂Q f, ∀ s, OnList R (restrictField D f) c s (z 1) → Appears D U (z 1) y 1 c s)
  have hG : ∀ᵐ f ∂diskLaw0 U, G f := by
    filter_upwards [allPairs ho hD hU hDU hz he, hB₀, hB₁,
      realizeLists hk hr hD hU hDU he 0, realizeLists hk hr hD hU hDU he 1]
      with f h1 h2 h3 h4 h5
    exact ⟨h1.and (h2.and h3), h4, h5⟩
  have hext := extend_read (μ := diskLaw0 U) (P := P)
    (L := fun f : Fld U => restrictField D f) (IGBlueprint.Lib.N2_3R.measurable_restrictField hsub)
    hRa hac hG
  filter_upwards [hext, hA₀, hA₁, hs D hD hDO, ht D hD hDO, hlistA, hlistB]
    with x hx hx₀ hx₁ hsa hsb hla hlb
  intro heq
  obtain ⟨f, hfD, hGf⟩ := hx.exists
  have hfD' : restrictField D f = restrictField D (b.read O x) := by rw [hfD, heq]
  have hoa : -(a.line x m).offset = θ 0 * chi k := by
    change -(-a.θ * a.p.σ - (m : ℝ) * a.p.r) =
      (a.θ * a.p.σ + (m : ℝ) * a.p.r) / chi k * chi k
    rw [div_mul_cancel₀ _ hchi]
    ring
  have hob : -(b.line x n).offset = θ 1 * chi k := by
    change -(-b.θ * b.p.σ - (n : ℝ) * b.p.r) =
      (b.θ * b.p.σ + (n : ℝ) * b.p.r) / chi k * chi k
    rw [div_mul_cancel₀ _ hchi]
    ring
  have hya := hGf.2.1 (a.line x m) (h₀ x hx₀).1 hoa
  have hyb := hGf.2.2 (b.line x n) (h₁ x hx₁).1 hob
  obtain ⟨y, ⟨hall, hy₀, hy₁⟩, hapa, hapb⟩ := (hGf.1.and (hya.and hyb)).exists
  refine ⟨z, θ, f, y, hfD, hall, ?_, ?_⟩
  · intro s hfr hpos hmark
    refine (h₀ x hx₀).2 f y hy₀ hfD s hfr hpos hmark (hapa s ?_)
    rw [hfD]
    exact hla s (hsa m s hfr hpos hmark)
  · intro s hfr hpos hmark
    refine (h₁ x hx₁).2 f y hy₁ hfD' s hfr hpos hmark (hapb s ?_)
    rw [hfD']
    exact hlb s (hsb n s hfr hpos hmark)

theorem capture (hk : flowing k) (hr : Sites k R) (hB : Banks k) (ho : Ordinary k T)
    (P : Measure Ω) (hp : IsProbabilityMeasure P) (O : Window) (a b : View Ω)
    (ha : a.valid P k O) (hb : b.valid P k O)
    (hs : Signals R P O a) (ht : Signals R P O b) :
    ∀ᵐ x ∂P, a.read O x = b.read O x → ∀ m n s t,
      (a.line x m).freshAt (b.line x n) s t → (a.line x m).pos s ∈ points O →
      a.l.marked a.b.U (a.γ x) s m → b.l.marked b.b.U (b.γ x) t n →
      Copy k T (a.read O x) (a.line x m) (b.line x n) s t := by
  obtain ⟨L,hL,hspec,hcov⟩ := twoDisks O
  letI : Countable ↥L := hL.to_subtype
  have hall := (ae_all_iff (μ := P) (ι := ↥L)).2 (fun p =>
    (ae_all_iff (μ := P) (ι := ℤ)).2 (fun m =>
      (ae_all_iff (μ := P) (ι := ℤ)).2 (fun n =>
        commonDraw hk hr hB ho P hp (hspec p.val p.property).1
          (hspec p.val p.property).2.1 (hspec p.val p.property).2.2.1
          (hspec p.val p.property).2.2.2.1 (hspec p.val p.property).2.2.2.2
          a b ha hb hs ht m n)))
  filter_upwards [hall] with x hx
  intro he m n s t hf hm h₁ h₂
  obtain ⟨p,hp',hw⟩ := hcov _ hm
  obtain ⟨z,θ,f,y,hfD,hall',ha',hb'⟩ := hx ⟨p,hp'⟩ m n he
  obtain ⟨j,l,u,hu,eu,ru⟩ := ha' s hf.1 hw h₁
  have hw' : (b.line x n).pos t ∈ points p.1 := hf.2.2 ▸ hw
  obtain ⟨j',l',v,hv,ev,rv⟩ := hb' t hf.2.1 hw' h₂
  have heq := eu.trans (hf.2.2.trans ev.symm)
  have hrule := hall' j l j' l' u v ⟨hu,hv,heq⟩ (eu.symm ▸ hw)
  rw [hfD] at hrule
  have hsub : p.1 ≤ O := fun w h => (hspec p hp').2.2.2.2.2 (subset_closure h)
  exact ⟨p.1,_,_,u,v,hsub,⟨hu,hv,heq⟩,ru,rv,hrule⟩

end IGBlueprint.Lib.N27_5
