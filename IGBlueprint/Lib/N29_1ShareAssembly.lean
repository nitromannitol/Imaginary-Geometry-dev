import IGBlueprint.Lib.N29_1TailShare
import IGBlueprint.Lib.N29_1TailBank
import IGBlueprint.Lib.N29_1Deck

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The start of a continuous passage piece is its initial position. -/
theorem start_piece {a : Passage} (ha : Continuous a.pos) (s t : ℝ) :
    (a.piece s t).start = pt (a.pos s) := by
  let P : RawCurve := ⟨fun u => pt (a.pos (s+(t-s)*u)),
    OnePoint.continuous_coe.comp (ha.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩
  have hP : a.piece s t = Curve.ofRaw P := N17_2Chart.ofFun_eq fun _ => rfl
  rw [hP, N4_3Rep.start_ofRaw]
  change pt (a.pos (s+(t-s)*0)) = _
  simp

/-- A common projected piece of two sampled proper log lines forces a directed
common tail of their physical rays under the all-contact common-field rule.
A reversed shared piece is ruled out by the last clause of LocalRule. -/
theorem common_tail_of_projected_shared {p : Seed} {θ φ : ℝ} {γ δ : Ray}
    {e f : PlaneRay} (he : e.generated) (hf : f.generated)
    (hte : Tendsto e.η atTop (Bornology.cobounded ℂ)) (htf : Tendsto f.η atTop (Bornology.cobounded ℂ))
    (hline : ∀ i j : ℤ, IsLine (Passage.logLine ⊤ γ p θ i) ∧ IsLine (Passage.logLine ⊤ δ p φ j))
    (hExpA : ∀ i t, Complex.exp ((Passage.logLine ⊤ γ p θ i).pos t) = e.η t)
    (hExpB : ∀ j t, Complex.exp ((Passage.logLine ⊤ δ p φ j).pos t) = f.η t)
    (hRule : ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ γ p θ i).pos s = (Passage.logLine ⊤ δ p φ j).pos t →
      ∃ (O : Window) (F : Fld O), LocalRule p.q (fun _ => univ) F
        ((Passage.logLine ⊤ γ p θ i).project 0) ((Passage.logLine ⊤ δ p φ j).project 0) s t)
    (h : ((Passage.logLine ⊤ γ p θ 0).project 0).sharedAny ((Passage.logLine ⊤ δ p φ 0).project 0)) :
    N24_5.STail e.path f.path := by
  let a := Passage.logLine ⊤ γ p θ 0
  let b := fun j : ℤ => Passage.logLine ⊤ δ p φ j
  have ha := properLine_of_isLine (hline 0 0).1
  have hb (j : ℤ) := properLine_of_isLine (hline 0 j).2
  obtain ⟨s, hs, u, hu, t, ht, v, hv, hsu, htv, hp⟩ := h
  change (a.project 0).piece s u = ((b 0).project 0).piece t v at hp
  have hca : Continuous (a.project 0).pos := (Complex.continuous_exp.comp ha.cont).add continuous_const
  have hcb : Continuous ((b 0).project 0).pos := (Complex.continuous_exp.comp (hb 0).cont).add continuous_const
  have heq := congrArg Curve.start hp
  rw [start_piece hca, start_piece hcb] at heq
  have heq' : Complex.exp (a.pos s) = Complex.exp ((b 0).pos t) := by
    have := OnePoint.coe_injective heq
    simpa [Passage.project] using this
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq'
  have hst : a.pos s = (b j).pos t := by
    change deck 0 (Ray.logPath ⊤ γ s) = deck j (Ray.logPath ⊤ δ t)
    change deck 0 (Ray.logPath ⊤ γ s) = deck 0 (Ray.logPath ⊤ δ t) + _ at hj
    rw [hj]
    simp [deck, fullTurn]
    ring
  have hpiece : (a.project 0).piece s u = ((b j).project 0).piece t v := by
    unfold Passage.piece at hp ⊢
    rw [show ((b j).project 0).pos = ((b 0).project 0).pos from project_logLine_pos _ _ _ _ _]
    exact hp
  have haI : a.I = univ := (hline 0 j).1.1
  have hbI : (b j).I = univ := (hline 0 j).2.1
  have hOut : (a.project 0).sameOut ((b j).project 0) s t := by
    obtain ⟨O, F, hR⟩ := hRule 0 j s t hst
    rcases lt_or_gt_of_ne htv with htv | hvt
    · exact ⟨u, by simp [Passage.project, haI], v, by simp [Passage.project, hbI], hsu, htv, hpiece⟩
    · exact (hR.2.2.2 ⟨u, by change u ∈ a.I; rw [haI]; trivial, v, by change v ∈ (b j).I; rw [hbI]; trivial,
        hsu, hvt, hpiece⟩).elim
  have hcontinue (r q : ℝ) (hrq : a.pos r = (b j).pos q)
      (hIn : (a.project 0).sameIn ((b j).project 0) r q) :
      (a.project 0).sameOut ((b j).project 0) r q := by
    obtain ⟨O, F, hR⟩ := hRule 0 j r q hrq
    obtain ⟨u', hu', v', hv', hru', hqv', he'⟩ := (hR.1 hIn).2
    exact ⟨u', hu', v', hv', hru', hqv', he'.1⟩
  obtain ⟨hc, hm, h0, hR⟩ := forward_common_lift_of_sameOut ha (hb j) haI hbI hst hOut hcontinue
  let R := Function.invFun (b j).pos ∘ a.pos
  have hmatch : ∀ r ∈ Ici s, e.η r = f.η (R r) := by
    intro r hr
    rw [← hExpA 0 r, ← hExpB j (R r), show (b j).pos (R r) = a.pos r from hR r hr]
  have hneA : e.η s ≠ 0 := hExpA 0 s ▸ Complex.exp_ne_zero _
  have hneB : f.η t ≠ 0 := hExpB j t ▸ Complex.exp_ne_zero _
  exact common_tail_of_forward_match he hf hte htf hneA hneB hm h0
    (surjOn_forward_match ha (hb j) hc hm h0 hR) hmatch

/-- The two actual conic-angle samples have no shared projected piece once all
their lifted contacts satisfy the full local rule. The no-common-tail proof uses
the existing stationary entrance-law and normalized-field recovery theorem. -/
theorem ae_no_sharedAny_of_all_contacts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed}
    {θ : Fin 2 → ℝ} {h : Ω → PlaneField} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4) (hg : RayFamily (.plane p.r) p P (fun _ => 0) θ h γ)
    {F : WPField p.r → PlaneRay} (hF : PlaneVersion p F)
    (hInv : HasLawOn (entrance p) (dyadicJoint p) (entrance p))
    (hd : 0 < (θ 1 - θ 0) * p.σ) (hdr : (θ 1 - θ 0) * p.σ < p.r)
    (hRule : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      ∃ (O : Window) (G : Fld O), LocalRule p.q (fun _ => univ) G
        ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0)
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t) :
    ∀ᵐ x ∂P, ¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) 0).project 0).sharedAny
      ((Passage.logLine ⊤ (γ x 1) p (θ 1) 0).project 0) := by
  let Y := fun (k : Fin 2) ω => reduceField p.r (moveField ⊤ 0 (θ k * p.σ) (h ω))
  have hQ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e :=
    ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he => he.1).and (ae_logProps hp hq)
  have hFQ := ae_planeVersion_of_property hp hF hQ
  have hY (k : Fin 2) : ∀ᵐ ω ∂P, (F (Y k ω)).generated ∧ LogProps (F (Y k ω)) := by
    have hl := RaySample.hasLaw_reduced hp (hg.2.2.2.1 k)
    apply ae_of_ae_map (p := fun y => (F y).generated ∧ LogProps (F y)) hl.1
    rwa [hl.2]
  filter_upwards [hY 0, hY 1, ae_sample_from_planeVersion (hg.2.2.2.1 0) hF,
    ae_sample_from_planeVersion (hg.2.2.2.1 1) hF, ae_isLine' hp hq hg,
    ae_no_common_tail_of_angle_samples hp hg hF hInv hd hdr, hRule] with x he hf ha hb hline ht hR
  obtain ⟨i, -, hγ⟩ := ha
  obtain ⟨j, -, hδ⟩ := hb
  let e := F (Y 0 x)
  let f := F (Y 1 x)
  have hExpA (m : ℤ) (r : ℝ) : Complex.exp ((Passage.logLine ⊤ (γ x 0) p (θ 0) m).pos r) = e.η r := by
    rw [hγ, exp_logLine he.2 i m p (θ 0) r, atPoint_sequence he.2.toTipProps i r]
  have hExpB (m : ℤ) (r : ℝ) : Complex.exp ((Passage.logLine ⊤ (γ x 1) p (θ 1) m).pos r) = f.η r := by
    rw [hδ, exp_logLine hf.2 j m p (θ 1) r, atPoint_sequence hf.2.toTipProps j r]
  intro hshared
  exact ht (common_tail_of_projected_shared he.1 hf.1 he.2.infty hf.2.infty
    (fun i j => ⟨hline 0 (θ 0) i, hline 1 (θ 1) j⟩) hExpA hExpB hR hshared)

end IGBlueprint.Lib.N29_1
