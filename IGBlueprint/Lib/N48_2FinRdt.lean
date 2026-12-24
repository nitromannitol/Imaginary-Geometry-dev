import IGBlueprint.Lib.N48_2FinRsp
import IGBlueprint.Lib.N48_2FinBnt
import IGBlueprint.Lib.N48_2FinKap

/-!
# Node 48.2: the boundary data of the surviving field

`Wn`: the point of change and the number of turns, as the unique pair with the property `Rsp`. `resp_ae`: the pair exists, and the mean of the field
given the rays is the mean with these boundary data. `rr_meas`: the data are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Good Ker Reads gfld)
open IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N36_2Fin (swp law_swp measurable_swp prj arl)

/-- The relation of the constants. -/
theorem hv_eq {K : ℝ} (hK : 0 < K) : (1 + crit K) * lam K = -lam K + π * chi (dual K) := by
  have h1 := N72_10Fin.chi_neg_dual hK
  have h2 : chi (dual K) = -chi K := by linarith
  have h3 : 0 < √K := Real.sqrt_pos.2 hK
  have h4 : √K * √K = K := Real.mul_self_sqrt hK.le
  have e1 : lam K = π / √K := rfl
  have e2 : chi K = 2 / √K - √K / 2 := rfl
  have e3 : crit K = √K * √K / 2 - 4 := by rw [h4]; rfl
  rw [h2, e1, e2, e3]
  field_simp
  ring

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- The turn of the second disk. -/
def i0 (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : ℤ := (L i h).groundIndex - (R m h).groundIndex

/-- The image of an end. -/
def xe (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (s : Side) (h : PlaneField) : ℝ :=
  (AA K G b q L R i m h).endImage s

/-- **The point of change and the number of turns.** -/
def Wn (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : ℝ × ℤ :=
  Classical.epsilon fun p => Rsp (bb K G b q L R i m h) (al K G b q L R i m h) (xe K G b q L R i m .left h) (xe K G b q L R i m .right h) (i0 L R i m h) p.1 p.2

/-- **The boundary data.** -/
def RR (K : ℝ) (G : HGraph) (b : ℕ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i m : ℕ) (h : PlaneField) : Dt :=
  (xe K G b q L R i m .left h, xe K G b q L R i m .right h, (Wn K G b q L R i m h).1, (Wn K G b q L R i m h).2)

namespace Env
variable (E : Env K G F q L R)
include E

theorem chi_pos : 0 < chi (dual K) := N31_5Fin.chi_pos E.flow

variable {i m : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y} {M : PlaneField → PlaneField}

/-- **The data exist, and the mean has the boundary values.** -/
theorem resp_ae (b : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m))
    (hK : Ker (plaw (sd (dual K))) Q (gfld (dual K) (L i)) M (off4 F (q i) (q m)))
    (hharm : ∀ᵐ h ∂plaw (sd (dual K)), HarmonicDist (M h) (points (off4 F (q i) (q m) h))) :
    ∀ᵐ h ∂PE K b q L R i m, Rsp (bb K G b q L R i m h) (al K G b q L R i m h) (xe K G b q L R i m .left h) (xe K G b q L R i m .right h) (i0 L R i m h)
        (Wn K G b q L R i m h).1 (Wn K G b q L R i m h).2 ∧
      ∀ w ∈ H, hvalue (M h) (Ps (lE K b q L R i h) (q i) (AA K G b q L R i m h) w) + Bt (dual K) (lE K b q L R i h) (AA K G b q L R i m h) w =
        (twoNewBanks K (RR K G b q L R i m h).1 (RR K G b q L R i m h).2.1 (RR K G b q L R i m h).2.2.1 (RR K G b q L R i m h).2.2.2).mean w := by
  filter_upwards [E.pe_mem b i m, E.pe_tw b i m, E.pe_ae.2 ((E.bnd₀ hQ hK hharm b).mono fun h h1 _ => h1), E.pe_ae.2 ((E.bnd₁ hQ hK hharm).mono fun h h1 _ => h1),
    E.pe_ae.2 (hharm.mono fun h h1 _ => h1), E.pe_ae.2 ((E.off_sub i m).mono fun h h1 _ => h1)] with h hE ⟨a1, T⟩ B₀ B₁ hM hO
  obtain ⟨W, n, h1, h2⟩ := T.resp E.pos rfl E.chi_pos (hv_eq E.pos) (off4 F (q i) (q m) h).isOpen (fun x hx => by
      have h3 : x ∈ points ((ctr (dual K) h).openSide (q i) .right) :=
        SphereTopology.isComp_subset (T.toSc.geo.prj_comp i T.toSc.walls) hx
      show x ∈ points (off4 F (q i) (q m) h) ↔ _
      rw [hO]
      exact ⟨fun h4 => h4.2, fun h4 => ⟨.inr h3, h4⟩⟩) hM ((R m h).groundIndex - (L i h).groundIndex - 1) rfl (B₀ hE.1) (B₁ _ a1)
  have e : -((R m h).groundIndex - (L i h).groundIndex - 1) - 1 = i0 L R i m h := by unfold i0; ring
  rw [e] at h1
  have h3 : Rsp (bb K G b q L R i m h) (al K G b q L R i m h) (xe K G b q L R i m .left h) (xe K G b q L R i m .right h) (i0 L R i m h) W n := h1
  have h4 := Classical.epsilon_spec (p := fun p : ℝ × ℤ => Rsp (bb K G b q L R i m h) (al K G b q L R i m h) (xe K G b q L R i m .left h)
    (xe K G b q L R i m .right h) (i0 L R i m h) p.1 p.2) ⟨(W, n), h3⟩
  obtain ⟨e1, e2⟩ := Rsp.uniq (b := bb K G b q L R i m h) T.along h3 h4
  refine ⟨h4, fun w hw => ?_⟩
  rw [show (RR K G b q L R i m h).2.2.1 = W from e1.symm, show (RR K G b q L R i m h).2.2.2 = n from e2.symm]
  exact h2 w hw

/-- **The boundary data are measurable.** -/
theorem rr_meas (b : ℕ) (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m))
    (hK : Ker (plaw (sd (dual K))) Q (gfld (dual K) (L i)) M (off4 F (q i) (q m)))
    (hharm : ∀ᵐ h ∂plaw (sd (dual K)), HarmonicDist (M h) (points (off4 F (q i) (q m) h))) :
    AEMeasurable (RR K G b q L R i m) (PE K b q L R i m) := by
  have hac : PE K b q L R i m ≪ plaw (sd (dual K)) := Measure.restrict_le_self.absolutelyContinuous
  have hx : ∀ s, AEMeasurable (xe K G b q L R i m s) (PE K b q L R i m) := fun s => edge_meas (E.aa_meas b i m) (E.pe_cut b i m) s
  have hi : AEMeasurable (i0 L R i m) (PE K b q L R i m) := by
    have m1 : AEMeasurable (fun h => (R m h).groundIndex) (plaw (sd (dual K))) :=
      N48_1Fin.ground_aem ((E.base b).right m).1.aemeasurable ((E.good m).mono fun h g => ⟨_, g.right.choose, g.world.nR _ Good.mem_z, g.right.choose_spec⟩)
    have m2 : AEMeasurable (fun h => (L i h).groundIndex) (plaw (sd (dual K))) :=
      N48_1Fin.ground_aem ((E.base b).left i).1.aemeasurable ((E.good i).mono fun h g => ⟨_, g.left.choose, g.world.nL _ Good.mem_z, g.left.choose_spec⟩)
    exact (m2.sub m1).mono_ac hac
  have h1 := rsp_meas ((E.resp_ae b hQ hK hharm).mono fun h h => h.1) ((E.pe_tw b i m).mono fun h T => T.2.along) ((E.pe_tw b i m).mono fun h T => T.2.bb_lift.1)
    (fun w hw => E.bb_meas b i m hw) (fun w hw => E.al_meas b i m hw) (hx .left) (hx .right) hi
  exact (hx .left).prodMk ((hx .right).prodMk (h1.1.prodMk h1.2))

end Env
end IGBlueprint.Lib.N48_2Fin
