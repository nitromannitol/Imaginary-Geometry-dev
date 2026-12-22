import IGBlueprint.Lib.N25_6TerminalMatchBanks
import IGBlueprint.Lib.N25_6GroundedRepresentative

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped N25Bank
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N27_5GroundedBank

/-- Transfer the actual launch and receiving means through the common
grounded representative using the two genuine collars. -/
theorem grounded_terminal_match {A : Window} {C : Corridor} {k hL hR a : ℝ}
    (hk : 0<k) (hfit : C.fits A) {g m₀ m₁ : ℂ→ℝ} (hg : Harmonic (points A) g)
    {r₀ r₁ R₀ R₁ : ℝ} (hr₀ : 0<r₀) (hr₁ : 0<r₁)
    (hsmall₀ : r₀<1/2) (hsmall₁ : r₁<1/2)
    (hR₀ : r₀≤R₀) (hR₁ : r₁≤R₁)
    (hcontacts : C.contacts⊆Ioo (-r₀) r₀ ∪ Ioo (1-r₁) (1+r₁))
    (hodd₀ : OddAcrossHyp[R₀,(g-m₀)∘C.f])
    (hodd₁ : OddAcrossHyp[R₁,(g-m₁)∘(fun z=>C.f (z+1))])
    (hL₀ : ∀ t∈Ioo (-r₀) 0,Tendsto (fun z=>m₀ (C.f z)-chi k*C.a z)
      (𝓝[H] (t:ℂ)) (𝓝 (-lam k)))
    (hR₀' : ∀ t∈Ioo 0 r₀,Tendsto (fun z=>m₀ (C.f z)-chi k*C.a z)
      (𝓝[H] (t:ℂ)) (𝓝 (lam k)))
    (hL₁ : ∀ t∈Ioo (1-r₁) 1,Tendsto (fun z=>m₁ (C.f z)-chi k*C.a z)
      (𝓝[H] (t:ℂ)) (𝓝 (hL-chi k*a)))
    (hR₁' : ∀ t∈Ioo 1 (1+r₁),Tendsto (fun z=>m₁ (C.f z)-chi k*C.a z)
      (𝓝[H] (t:ℂ)) (𝓝 (hR-chi k*a)))
    (hbound₀ : ∃ M : ℝ,∀ᶠ z in 𝓝[H] (0:ℂ),|m₀ (C.f z)-chi k*C.a z|≤M)
    (hbound₁ : ∃ M : ℝ,∀ᶠ z in 𝓝[H] (1:ℂ),|m₁ (C.f z)-chi k*C.a z|≤M) :
    C.matched k (terminalWord k hL hR a) g := by
  have hpot₀ (t : ℝ) (ht:t∈Ioo (-r₀) r₀) :
      Tendsto (fun z=>g (C.f z)-m₀ (C.f z)) (𝓝[H] (t:ℂ)) (𝓝 0) :=
    oddAcross_base_limit hodd₀ ⟨by linarith [ht.1],ht.2.trans_le hR₀⟩
  have hpot₁ (t:ℝ) (ht:t∈Ioo (1-r₁) (1+r₁)) :
      Tendsto (fun z=>g (C.f z)-m₁ (C.f z)) (𝓝[H] (t:ℂ)) (𝓝 0) :=
    translated_odd_limit hodd₁ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hTransfer {m : ℂ→ℝ} {t c : ℝ}
      (hp : Tendsto (fun z=>g (C.f z)-m (C.f z)) (𝓝[H] (t:ℂ)) (𝓝 0))
      (hm : Tendsto (fun z=>m (C.f z)-chi k*C.a z) (𝓝[H] (t:ℂ)) (𝓝 c)) :
      Tendsto (fun z=>g (C.f z)-chi k*C.a z) (𝓝[H] (t:ℂ)) (𝓝 c) := by
    have hh:=hp.add hm
    rw [zero_add] at hh
    exact hh.congr fun z=>by ring
  have hBound {m : ℂ→ℝ} {t : ℝ}
      (hp : Tendsto (fun z=>g (C.f z)-m (C.f z)) (𝓝[H] (t:ℂ)) (𝓝 0))
      (hm : ∃ M : ℝ,∀ᶠ z in 𝓝[H] (t:ℂ),|m (C.f z)-chi k*C.a z|≤M) :
      ∃ M : ℝ,∀ᶠ z in 𝓝[H] (t:ℂ),|g (C.f z)-chi k*C.a z|≤M := by
    obtain ⟨M,hM⟩:=hm
    have hp' :=hp.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)|<1))
    refine ⟨1+M,?_⟩
    filter_upwards [hp',hM] with z hz hM
    rw [show g (C.f z)-chi k*C.a z =
      (g (C.f z)-m (C.f z))+(m (C.f z)-chi k*C.a z) by ring]
    exact (abs_add_le _ _).trans (add_le_add hz.le hM)
  apply terminal_word_matches_banks hk hfit hg hr₀ hr₁ hsmall₀ hsmall₁ hcontacts
  · intro t ht
    exact hTransfer (hpot₀ t ⟨ht.1,ht.2.trans hr₀⟩) (hL₀ t ht)
  · intro t ht
    exact hTransfer (hpot₀ t ⟨by linarith [ht.1],ht.2⟩) (hR₀' t ht)
  · intro t ht
    exact hTransfer (hpot₁ t ⟨ht.1,by linarith [ht.2]⟩) (hL₁ t ht)
  · intro t ht
    exact hTransfer (hpot₁ t ⟨by linarith [ht.1],ht.2⟩) (hR₁' t ht)
  · intro t ht
    rcases (show t=0∨t=1 by simpa using ht) with rfl|rfl
    · exact hBound (hpot₀ 0 ⟨by linarith,hr₀⟩) hbound₀
    · exact hBound (hpot₁ 1 ⟨by linarith,by linarith⟩) hbound₁

end IGBlueprint.Lib.N25_6
