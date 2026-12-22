import IGBlueprint.Lib.N25_6TerminalMatched
import IGBlueprint.Lib.N25_6TerminalWordBanks
import IGBlueprint.Lib.N25_6TerminalMeanBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped N25Bank
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N27_5GroundedBank

/-- A translated real collar preserves the grounded potential's zero
approach value, at the mark as well as at either bank. -/
theorem translated_odd_limit {g m : ℂ→ℝ} {f : ℂ→ℂ} {c r : ℝ}
    (h : OddAcrossHyp[r,(g-m)∘(fun z=>f (z+c))])
    {t : ℝ} (ht : t∈Ioo (c-r) (c+r)) :
    Tendsto (fun z=>g (f z)-m (f z)) (𝓝[H] (t:ℂ)) (𝓝 0) := by
  have hT : Tendsto (fun z:ℂ=>z-c) (𝓝[H] (t:ℂ)) (𝓝[H] ((t-c:ℝ):ℂ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,?_⟩
    · have h1 : Continuous fun z:ℂ=>z-c := continuous_id.sub continuous_const
      simpa using (h1.tendsto (t:ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=H) (a:=(t:ℂ))] with z hz
      show 0<(z-c).im
      simpa using (show 0<z.im from hz)
  have hh:= (oddAcross_base_limit h (show t-c∈Ioo (-r) r from ⟨by linarith [ht.1],by linarith [ht.2]⟩)).comp hT
  simpa [Function.comp_def,sub_add_cancel] using hh

/-- Four actual finite-chart bank limits and bounds at the two marks
suffice for the strict corridor matching hypothesis. -/
theorem terminal_word_matches_banks {A : Window} {C : Corridor} {k hL hR a : ℝ}
    (hk : 0<k) (hfit : C.fits A) {g : ℂ→ℝ} (hg : Harmonic (points A) g)
    {r₀ r₁ : ℝ} (hr₀ : 0<r₀) (hr₁ : 0<r₁) (hsmall₀ : r₀<1/2) (hsmall₁ : r₁<1/2)
    (hcontacts : C.contacts⊆Ioo (-r₀) r₀ ∪ Ioo (1-r₁) (1+r₁))
    (hL₀ : ∀ t∈Ioo (-r₀) 0,Tendsto (fun z=>g (C.f z)-chi k*C.a z)
      (𝓝[H] (t:ℂ)) (𝓝 (-lam k)))
    (hR₀ : ∀ t∈Ioo 0 r₀,Tendsto (fun z=>g (C.f z)-chi k*C.a z)
      (𝓝[H] (t:ℂ)) (𝓝 (lam k)))
    (hL₁ : ∀ t∈Ioo (1-r₁) 1,Tendsto (fun z=>g (C.f z)-chi k*C.a z)
      (𝓝[H] (t:ℂ)) (𝓝 (hL-chi k*a)))
    (hR₁ : ∀ t∈Ioo 1 (1+r₁),Tendsto (fun z=>g (C.f z)-chi k*C.a z)
      (𝓝[H] (t:ℂ)) (𝓝 (hR-chi k*a)))
    (hbound : ∀ t∈({0,1}:Set ℝ),∃ M : ℝ,∀ᶠ z in 𝓝[H] (t:ℂ),
      |g (C.f z)-chi k*C.a z|≤M) :
    C.matched k (terminalWord k hL hR a) g := by
  let w:=terminalWord k hL hR a
  let I:=Ioo (-r₀) r₀ ∪ Ioo (1-r₁) (1+r₁)
  have hI : IsOpen I:=isOpen_Ioo.union isOpen_Ioo
  have hmarks : w.marks={0,1/2,1}:=terminalWord_marks k hL hR a
  obtain ⟨hW₀,hW₁,hW₂,hW₃⟩:=terminalWord_bank_values hk hL hR a
  have hlim (t:ℝ) (ht:t∈I) (htE:t∉w.marks) :
      Tendsto (fun z=>g (C.f z)-chi k*C.a z) (𝓝[H] (t:ℂ)) (𝓝 (w.heights k t)) := by
    rcases ht with ht|ht
    · rcases lt_trichotomy t 0 with hneg|he|hpos
      · rw [hW₀ t hneg]; exact hL₀ t ⟨ht.1,hneg⟩
      · exact False.elim (htE (hmarks.symm ▸ (by simp [he] : t∈({0,1/2,1}:Set ℝ))))
      · rw [hW₁ t ⟨hpos,ht.2.trans hsmall₀⟩]; exact hR₀ t ⟨hpos,ht.2⟩
    · rcases lt_trichotomy t 1 with hneg|he|hpos
      · rw [hW₂ t ⟨by linarith [ht.1],hneg⟩]; exact hL₁ t ⟨ht.1,hneg⟩
      · exact False.elim (htE (hmarks.symm ▸ (by simp [he] : t∈({0,1/2,1}:Set ℝ))))
      · rw [hW₃ t hpos]; exact hR₁ t ⟨hpos,ht.2⟩
  apply terminal_corridor_matched (terminal_corridor_harmonic hfit hg)
    (show ({0,1/2,1}:Set ℝ).Finite by simp)
  intro x hx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hCollar⟩:=hfit
  obtain ⟨r,hr,hC,_⟩:=hCollar x hx
  obtain ⟨d,hd,hD⟩:=Metric.isOpen_iff.1 hI x (hcontacts hx)
  let ε:=min r d
  have hε : 0<ε:=lt_min hr hd
  have hmem (t:ℝ) (ht:t∈Ioo (x-ε) (x+ε)) : t∈I := by
    apply hD
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,min_le_right r d]
  refine ⟨ε,hε,(inter_subset_inter_left _ (ball_subset_ball (min_le_left r d))).trans hC,?_,?_⟩
  · intro t ht htE
    have hOff : t∉w.marks:=hmarks.symm ▸ htE
    have h := (hlim t (hmem t ht) hOff).sub ((N2_2Integrand.mean_ext w k).2.2 t hOff)
    have h' := h
    unfold Word.heights at h'
    rw [sub_self] at h'
    exact h'
  · intro t ht htE
    have htI:=hmem t ht
    have hnot : t≠1/2 := by
      intro he
      rcases htI with htI|htI
      · linarith [htI.2]
      · linarith [htI.1]
    have hnot' : t≠2⁻¹ := by rwa [←one_div]
    have ht01 : t∈({0,1}:Set ℝ) := by simpa [hnot'] using htE
    obtain ⟨M,hM⟩:=hbound t ht01
    obtain ⟨B,hB⟩:=(N2_2Integrand.mean_ext w k).2.1
    obtain ⟨δ,hδ,hδM⟩:=Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hM)
    refine ⟨δ,hδ,M+B,fun z hz=>?_⟩
    exact (abs_sub _ _).trans (add_le_add (hδM hz.1 hz.2) (hB z hz.2))

end IGBlueprint.Lib.N25_6
