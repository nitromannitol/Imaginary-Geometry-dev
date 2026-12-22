import IGBlueprint.Lib.N25_6CountableTubeCover

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-- Genuine half-collars in a tube imply relative neighborhoods
of both endpoints in the fixed past domain. Thus the whole
closed crossing has an ambient open neighborhood whose intersection
with the past domain is already interior to the tube. -/
theorem tube_relative_neighborhood {U V : Set ℂ} (hU : IsOpen U)
    {γ : ℝ→ℂ} (hγ : γ '' Ioo (0:ℝ) 1⊆U)
    {J₀ J₁ P₀ P₁ : ℂ→ℂ}
    (hP₀ : ContinuousAt P₀ (γ 0)) (hP₁ : ContinuousAt P₁ (γ 1))
    (hPzero₀ : P₀ (γ 0)=0) (hPzero₁ : P₁ (γ 1)=0)
    (hPH₀ : MapsTo P₀ V H) (hPH₁ : MapsTo P₁ V H)
    (hJP₀ : ∀ w∈V,J₀ (P₀ w)=w) (hJP₁ : ∀ w∈V,J₁ (P₁ w)=w)
    (hCol₀ : ∃ d>0,J₀ '' (ball (0:ℂ) d∩H)⊆U)
    (hCol₁ : ∃ d>0,J₁ '' (ball (0:ℂ) d∩H)⊆U) :
    ∃ O : Set ℂ,IsOpen O∧γ '' Icc (0:ℝ) 1⊆O∧O∩V⊆U := by
  obtain ⟨d₀,hd₀,hsub₀⟩:=hCol₀
  obtain ⟨d₁,hd₁,hsub₁⟩:=hCol₁
  obtain ⟨r₀,hr₀,hrP₀⟩:=Metric.eventually_nhds_iff.1
    (hP₀.eventually (by rw [hPzero₀];exact ball_mem_nhds _ hd₀))
  obtain ⟨r₁,hr₁,hrP₁⟩:=Metric.eventually_nhds_iff.1
    (hP₁.eventually (by rw [hPzero₁];exact ball_mem_nhds _ hd₁))
  let O:=U∪ball (γ 0) r₀∪ball (γ 1) r₁
  refine ⟨O,(hU.union isOpen_ball).union isOpen_ball,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl|ht₀
    · exact Or.inl (Or.inr (mem_ball_self hr₀))
    rcases lt_or_eq_of_le ht.2 with ht₁|rfl
    · exact Or.inl (Or.inl (hγ ⟨t,⟨ht₀,ht₁⟩,rfl⟩))
    · exact Or.inr (mem_ball_self hr₁)
  · intro w hw
    rcases hw.1 with (hw'|hw')|hw'
    · exact hw'
    · exact hsub₀ ⟨P₀ w,⟨hrP₀ hw',hPH₀ hw.2⟩,hJP₀ w hw.2⟩
    · exact hsub₁ ⟨P₁ w,⟨hrP₁ hw',hPH₁ hw.2⟩,hJP₁ w hw.2⟩

end IGBlueprint.Lib.N25_6
