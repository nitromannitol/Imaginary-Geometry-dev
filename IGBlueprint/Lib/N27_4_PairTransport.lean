import IGBlueprint.Lib.N27_4_TipPairs
import IGBlueprint.Lib.N27_4_SingleTransport

/-!
# Node 27.4: the common pair angle of the two visible segments

One chart opens both slits. A single continuous pair angle on the half plane with both real tips
transports the secant angles of both visible segments into those of the two chords.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

theorem conformal_twoSlit_secant_transport
    {k θ_a θ_b x_a x_b a_aff b_aff : ℝ} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {a₀_arg : ℂ → ℝ}
    {w_a w_b : Word} {S_a S_b : Stage} {s_a s_b : ℝ≥0} {nx ny : MushroomNestSpec}
    {c_a c_b : Curve}
    (ha_aff : 0 < a_aff)
    (hB_h : InteractingSLE.IsHPHull B)
    (hAaB : InteractingSLE.fillH (S_a.track s_a) ⊆ B)
    (hAbB : InteractingSLE.fillH (S_b.track s_b) ⊆ B)
    (hmo_f₀ : ∀ w ∈ H, ConformalImage.mapOut B (f₀ w) = (a_aff : ℂ) * w + (b_aff : ℂ))
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (ha₀_l : Lift H f₀ a₀_arg)
    (ha₀_eq : ∀ w ∈ H, a₀_arg w = -(InteractingSLE.Restart.canonDerivLog B (f₀ w)).im)
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hfext_a : f_ext (x_a : ℂ) = S_a.η s_a) (hfext_b : f_ext (x_b : ℂ) = S_b.η s_b)
    (hxab_ne : x_a ≠ x_b → f_ext (x_a : ℂ) ≠ f_ext (x_b : ℂ))
    (hBa_v : (postCutLaunch w_a S_a s_a f₀ f_ext a₀_arg x_a).valid nx.toNest)
    (hBb_v : (postCutLaunch w_b S_b s_b f₀ f_ext a₀_arg x_b).valid ny.toNest)
    (hc_a : c_a = ((postCutLaunch w_a S_a s_a f₀ f_ext a₀_arg x_a).segment nx.toNest (S_a.liftedFuture s_a)).map (translate x_a))
    (hc_b : c_b = ((postCutLaunch w_b S_b s_b f₀ f_ext a₀_arg x_b).segment ny.toNest (S_b.liftedFuture s_b)).map (translate x_b))
    (hSa : S_a.generated ∧ Continuous S_a.W ∧ S_a.W 0 = 0 ∧ S_a.life = ⊤ ∧
      S_a.path.Simple ∧ halfChord S_a.path ∧ MapsTo S_a.path.run (Ioo 0 1) half)
    (hSb : S_b.generated ∧ Continuous S_b.W ∧ S_b.W 0 = 0 ∧ S_b.life = ⊤ ∧
      S_b.path.Simple ∧ halfChord S_b.path ∧ MapsTo S_b.path.run (Ioo 0 1) half)
    (hsa : 0 < s_a) (hsb : 0 < s_b) :
    let a := boundaryPassage k θ_a c_a
    let b := boundaryPassage k θ_b c_b
    let a₀ := boundaryPassage k θ_a S_a.path
    let b₀ := boundaryPassage k θ_b S_b.path
    ∃ (τ_a τ_b : ℝ → ℝ) (L_f : ℂ → ℂ → ℝ),
      ContinuousOn τ_a (Ico 0 1) ∧ StrictMonoOn τ_a (Ico 0 1) ∧ MapsTo τ_a (Ico 0 1) (Ioo 0 1) ∧
      ContinuousOn τ_b (Ico 0 1) ∧ StrictMonoOn τ_b (Ico 0 1) ∧ MapsTo τ_b (Ico 0 1) (Ioo 0 1) ∧
      PairLift H f₀ L_f ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, f₀ (a.pos u) = a₀.pos (τ_a u)) ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, f₀ (b.pos v) = b₀.pos (τ_b v)) ∧
      (∀ p ∈ secantDomain (Ico (0 : ℝ) 1), a.arg p.1 p.2 + L_f (a.pos p.1) (a.pos p.2) = a₀.arg (τ_a p.1) (τ_a p.2)) ∧
      (∀ p ∈ secantDomain (Ico (0 : ℝ) 1), b.arg p.1 p.2 + L_f (b.pos p.1) (b.pos p.2) = b₀.arg (τ_b p.1) (τ_b p.2)) := by
  intro a b a₀ b₀
  have ho : IsOpen H := QuantumZipper.isOpen_H
  let K : Set ℂ := H ∪ {(x_a : ℂ), (x_b : ℂ)}
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ Hbar := fun x => (Complex.ofReal_im x).ge
  have hHK : H ⊆ K := subset_union_left
  have hKb : K ⊆ Hbar := by
    rintro z (hz | hz)
    · exact QuantumZipper.H_subset_Hbar hz
    · rcases hz with h | h
      · rw [h]
        exact hreal x_a
      · rw [mem_singleton_iff.1 h]
        exact hreal x_b
  have hKcl : K ⊆ closure H := fun z hz => by
    have h1 : closure H = Hbar := QuantumZipper.CA.Car.closure_H_eq_Hbar
    rw [h1]
    exact hKb hz
  have haK : (x_a : ℂ) ∈ K := Or.inr (Or.inl rfl)
  have hbK : (x_b : ℂ) ∈ K := Or.inr (Or.inr rfl)
  have htip : ∀ {S : Stage} {s : ℝ≥0}, (S.generated ∧ Continuous S.W ∧ S.W 0 = 0 ∧ S.life = ⊤ ∧
      S.path.Simple ∧ halfChord S.path ∧ MapsTo S.path.run (Ioo 0 1) half) → 0 < s →
      InteractingSLE.fillH (S.track s) ⊆ B → S.η s ∈ B := by
    intro S s hS hs hB
    obtain ⟨hg, hW, h0, hl, hsi, hch, hint⟩ := hS
    exact hB (inter_subset_fillH
      ⟨eta_mem_H_of_pos hg hW h0 hl hsi hch hint hs, s, ⟨zero_le, le_rfl⟩, rfl⟩)
  have hTB : ∀ z ∈ ({(x_a : ℂ), (x_b : ℂ)} : Set ℂ), f_ext z ∈ B := by
    rintro z (h | h)
    · rw [h, hfext_a]
      exact htip hSa hsa hAaB
    · rw [mem_singleton_iff.1 h, hfext_b]
      exact htip hSb hsb hAbB
  have hHB : ∀ z ∈ H, f_ext z ∉ B := fun z hz => by
    rw [hfext_eq hz]
    exact (hf₀_bij.mapsTo hz).2
  have hab : f_ext (x_a : ℂ) = f_ext (x_b : ℂ) → (x_a : ℂ) = (x_b : ℂ) := fun h => by
    by_contra hne
    exact hxab_ne (fun h' => hne (congrArg _ h')) h
  have hinj : InjOn f_ext K := by
    rintro z (hz | hz) w (hw | hw) hzw
    · rw [hfext_eq hz, hfext_eq hw] at hzw
      exact hf₀_bij.injOn hz hw hzw
    · exact absurd (hzw ▸ hTB w hw) (hHB z hz)
    · exact absurd (hzw ▸ hTB z hz) (hHB w hw)
    · rcases hz with h | h <;> rcases hw with h' | h'
      · rw [h, h']
      · rw [h, mem_singleton_iff.1 h'] at hzw ⊢
        exact hab hzw
      · rw [mem_singleton_iff.1 h, h'] at hzw ⊢
        exact (hab hzw.symm).symm
      · rw [mem_singleton_iff.1 h, mem_singleton_iff.1 h']
  have hd : DifferentiableOn ℂ f_ext H := hf₀_d.congr fun z hz => hfext_eq hz
  have hlift : Lift H f_ext a₀_arg := ⟨ha₀_l.1, fun z hz => by
    have h1 : f_ext =ᶠ[𝓝 z] f₀ := Filter.eventuallyEq_of_mem (ho.mem_nhds hz) hfext_eq
    rw [h1.deriv_eq]
    exact ha₀_l.2 z hz⟩
  obtain ⟨L, hpl, hdg, hLc, hLa⟩ := tip_pairs hHK hKcl (hfext_c.mono hKb) hinj hd hlift
  have hα : ∀ z ∈ H, L z z = -(InteractingSLE.Restart.canonDerivLog B (f₀ z)).im := fun z hz =>
    (hdg z hz).trans (ha₀_eq z hz)
  obtain ⟨τ_a, ha1, ha2, ha3, ha4, ha5⟩ := single_transport (k := k) (θ := θ_a) ha_aff hB_h hAaB hmo_f₀
    hf₀_bij hfext_eq hfext_c hfext_a hd hHK hKb haK hpl hLc hLa hα hBa_v hc_a hSa hsa
  obtain ⟨τ_b, hb1, hb2, hb3, hb4, hb5⟩ := single_transport (k := k) (θ := θ_b) ha_aff hB_h hAbB hmo_f₀
    hf₀_bij hfext_eq hfext_c hfext_b hd hHK hKb hbK hpl hLc hLa hα hBb_v hc_b hSb hsb
  refine ⟨τ_a, τ_b, L, ha1, ha2, ha3, hb1, hb2, hb3, ⟨?_, fun z hz w hw hne => ?_⟩, ha4, hb4, ha5, hb5⟩
  · exact hpl.1.mono fun p hp => ⟨hHK hp.1, hHK hp.2.1, hp.2.2⟩
  · have h1 := hpl.2 z (hHK hz) w (hHK hw) hne
    rw [hfext_eq hz, hfext_eq hw] at h1
    exact h1

end IGBlueprint.Lib.N27_4
