import IGBlueprint.Lib.N4_6ActualRotation
import IGBlueprint.Lib.N4_6RationalWindow

/-! In a rational physical receiving window, the whole genuine forward bank
belongs to a single local receiving component, the one selected by the actual
post-stop access. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6ForwardStrip

open IGBlueprint IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6Component
open IGBlueprint.Lib.N4_6RationalWindow IGBlueprint.Lib.N4_6BankAccess
open IGBlueprint.Lib.N4_6ForwardClear IGBlueprint.Lib.N4_6AccessCollar
open IGBlueprint.Lib.N4_6BankStrip IGBlueprint.Lib.N2_8
open QuantumZipper (Hbar)

/-- A real point is in the spherical rational neighborhood precisely on its
diameter interval. -/
theorem realPt_mem_rationalNeighborhood (j : ℚ × ℚ) (y : ℝ) :
    realPt y ∈ rationalNeighborhood j ↔ y ∈ Ioo ((j.1 : ℝ)-(j.2 : ℝ)) ((j.1 : ℝ)+(j.2 : ℝ)) := by
  have he : realPt y ∈ rationalNeighborhood j ↔ (y : ℂ) ∈ ball ((j.1 : ℝ) : ℂ) (j.2 : ℝ) := by
    constructor
    · rintro ⟨w,hw,he⟩
      exact OnePoint.coe_injective he ▸ hw
    · exact fun hy => ⟨y,hy,rfl⟩
  rw [he,mem_ball,Complex.dist_eq,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt]
  constructor
  · intro h; exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · intro h; exact ⟨by linarith [h.1],by linarith [h.2]⟩

/-- The forward genuine bank in a rational neighborhood containing the
opening is itself one real open interval. -/
theorem forward_interval {C : Cap} {s : Side} {x : ℝ} {j : ℚ × ℚ}
    (hx : realPt x ∈ rationalNeighborhood j)
    (hbase : ∀ y : ℝ, realPt y ∈ rationalNeighborhood j → y ∈ Ioo C.l C.r) :
    ∃ l r : ℝ, forward C s x ∩ {y | realPt y ∈ rationalNeighborhood j} = Ioo l r := by
  have hx' := (realPt_mem_rationalNeighborhood j x).1 hx
  cases s
  · refine ⟨(j.1 : ℝ)-(j.2 : ℝ),x,?_⟩
    ext y
    constructor
    · intro hy
      exact ⟨((realPt_mem_rationalNeighborhood j y).1 hy.2).1,by simpa [forward,Side.sign] using hy.1.2⟩
    · intro hy
      have hyO := (realPt_mem_rationalNeighborhood j y).2 ⟨hy.1,hy.2.trans hx'.2⟩
      exact ⟨⟨hbase y hyO,by simpa [Side.sign] using hy.2⟩,hyO⟩
  · refine ⟨x,(j.1 : ℝ)+(j.2 : ℝ),?_⟩
    ext y
    constructor
    · intro hy
      exact ⟨by simpa [forward,Side.sign] using hy.1.2,((realPt_mem_rationalNeighborhood j y).1 hy.2).2⟩
    · intro hy
      have hyO := (realPt_mem_rationalNeighborhood j y).2 ⟨hx'.1.trans hy.1,hy.2⟩
      exact ⟨⟨hbase y hyO,by simpa [Side.sign] using hy.1⟩,hyO⟩

/-- All the forward bank's local upper collars in the rational receiving
window belong to the receiving component entered by the actual chart. -/
theorem forward_strip_in_component {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r) {j : ℚ × ℚ}
    (hxO : realPt x ∈ rationalNeighborhood j)
    (hbase : ∀ y : ℝ, realPt y ∈ rationalNeighborhood j → y ∈ Ioo C.l C.r)
    {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a s t)
    (hcontact : pt (a.η t) = A.f (realPt x)) {p₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hPc : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar)) :
    let O := rationalNeighborhood j
    let U := localOff (points C.inside ∩ pt ⁻¹' O) A (a.segment t)
    let L := connectedComponentIn U p₀
    MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ H) L →
    ∀ y ∈ forward C s x, realPt y ∈ O → ∃ ε > 0, ball (y : ℂ) ε ∩ H ⊆ L := by
  dsimp only
  intro hPm
  let O := rationalNeighborhood j
  let U := localOff (points C.inside ∩ pt ⁻¹' O) A (a.segment t)
  let L := connectedComponentIn U p₀
  have hO := rationalNeighborhood_open j
  have hUH : U ⊆ H := fun z hz => IGBlueprint.Lib.N4_1.inside_le_hWin hC hz.1.1
  obtain ⟨p,hplim,hp⟩ := exists_bank_access hC hA hx hg hW h0 ht0 ht hrec hcontact
  haveI : (𝓝[forward C s x] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (forward_closure hx)
  have hOevent : ∀ᶠ y in 𝓝[forward C s x] x, realPt y ∈ O :=
    ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually (hO.mem_nhds hxO)
  have hpc := (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hplim
  rw [ofReal_zero] at hpc
  have hself : ∀ᶠ y in 𝓝[forward C s x] x, y ∈ forward C s x := self_mem_nhdsWithin
  obtain ⟨y₀,hy₀,hy₀O,hy₀p⟩ := (hself.and (hOevent.and (hpc.eventually (ball_mem_nhds (0 : ℂ) hr)))).exists
  obtain ⟨ε,hε,hcol⟩ := forward_bank_collar hC hA hx hg hrec hcontact hO hy₀ hy₀O
  have hLcol := collar_of_access hUH hr hPc hPm hy₀p (hp y₀ hy₀).2.2 hε hcol
  obtain ⟨l,R,hJ⟩ := forward_interval (s := s) hxO hbase
  have hJcol : ∀ y ∈ Ioo l R, ∃ ε > 0, ball (y : ℂ) ε ∩ H ⊆ U := by
    intro y hy
    rw [← hJ] at hy
    exact forward_bank_collar hC hA hx hg hrec hcontact hO hy.1 hy.2
  have hy₀J : y₀ ∈ Ioo l R := hJ ▸ (show y₀ ∈ forward C s x ∩ {y | realPt y ∈ rationalNeighborhood j} from ⟨hy₀,hy₀O⟩)
  intro y hy hyO
  have hyJ : y ∈ Ioo l R := hJ ▸ (show y ∈ forward C s x ∩ {y | realPt y ∈ rationalNeighborhood j} from ⟨hy,hyO⟩)
  exact collars_same_component hy₀J hJcol hε hLcol y hyJ

end IGBlueprint.Lib.N4_6ForwardStrip
