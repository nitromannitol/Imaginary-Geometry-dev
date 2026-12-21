import IGBlueprint.Lib.N28_2OpeningEarly
import IGBlueprint.Lib.N1_1Lift

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N4_3Rep

/-- Early contact of a canonical curve is early contact of the
actual raw clock whenever its clock has no initial constant
interval. This is the conversion needed for the recorded radial
opening, whose time is the actual capacity time. -/
theorem raw_early_of_canonical {p : RawCurve} {e : Side}
    (hclock : ∀ t : unitInterval,0<t → 0<Curve.clock p t)
    (h : ∀ ε : ℝ,0<ε → ∃ t∈Ioo (0:ℝ) (min 1 ε),(Curve.ofRaw p).run t∈e.physicalRay) :
    ∀ ε : ℝ,0<ε → ∃ t : unitInterval,0<t ∧ (t:ℝ)<ε ∧ p t∈e.physicalRay := by
  have hL : 0<Curve.clock p 1 := hclock 1 zero_lt_one
  intro ε hε
  let v : unitInterval := ⟨min (ε/2) 1,⟨(lt_min (half_pos hε) one_pos).le,min_le_right _ _⟩⟩
  have hv : 0<v := lt_min (half_pos hε) one_pos
  have hvε : (v:ℝ)<ε := (min_le_left _ _).trans_lt (by linarith)
  have hΦv : 0<(Phi p v:ℝ) := by rw [Phi_coe p hL]; exact div_pos (hclock v hv) hL
  obtain ⟨s,hs,hc⟩ := h (Phi p v) hΦv
  have hsI : s∈unitInterval := ⟨hs.1.le,hs.2.le.trans (min_le_left _ _)⟩
  obtain ⟨u,hu⟩ := Phi_surj p hL ⟨s,hsI⟩
  have hu0 : 0<u := by
    refine lt_of_le_of_ne u.2.1 ?_
    intro he
    have he' : u=0 := Subtype.ext he.symm
    rw [he',Phi_zero p hL] at hu
    exact hs.1.ne' (congrArg Subtype.val hu).symm
  have huv : u<v := by
    by_contra! hle
    have hh := Phi_mono p hle
    rw [hu] at hh
    exact (hs.2.trans_le (min_le_right _ _)).not_ge hh
  refine ⟨u,hu0,(show (u:ℝ)<(v:ℝ) from huv).trans hvε,?_⟩
  rwa [← N1_1.rep_ofRaw_Phi hL,hu,← N1_2.run_eq_rep] 

/-- No initial constant interval guarantees strict positive raw
clock on every positive initial cut. -/
theorem clock_pos_of_no_initial_pause {p : RawCurve}
    (h : ∀ t : unitInterval,0<t → ∃ u≤t,p u≠p 0) :
    ∀ t : unitInterval,0<t → 0<Curve.clock p t := by
  intro t ht
  obtain ⟨u,hu,hne⟩ := h t ht
  refine lt_of_le_of_ne (clock_nonneg p t) fun hz => ?_
  have huClock : Curve.clock p u=0 := le_antisymm ((clock_mono p hu).trans hz.symm.le) (clock_nonneg p u)
  have h0u : Curve.clock p 0=Curve.clock p u := by rw [clock_zero,huClock]
  exact hne (eq_of_clock_eq p (show (0:unitInterval)≤u from u.2.1) h0u).symm

end IGBlueprint.Lib.N28_2
