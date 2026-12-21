import IGBlueprint.Lib.N22_1StoppedTraceUnique

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- Two stopped rays whose angles agree through the earlier of their
truncated exits have identical marked histories at that deterministic
cut. -/
theorem truncated_trace_unique {a b : PlaneRay} {V : Window} (t : ℝ)
    (ha : a.stoppedAt V) (hb : b.stoppedAt V)
    (hga : a.geometricTo (a.exitTime V)) (hgb : b.geometricTo (b.exitTime V))
    (hU : EqOn a.U b.U (Iic (min (min t (a.exitTime V)) (min t (b.exitTime V)))))
    (hX : EqOn a.X b.X (Iic (min (min t (a.exitTime V)) (min t (b.exitTime V))))) :
    (min t (a.exitTime V),a.absolute (min t (a.exitTime V)))=
      (min t (b.exitTime V),b.absolute (min t (b.exitTime V))) := by
  let A := min t (a.exitTime V)
  let B := min t (b.exitTime V)
  let T := min A B
  have hTa : T≤a.exitTime V := (min_le_left _ _).trans (min_le_right _ _)
  have hTb : T≤b.exitTime V := (min_le_right _ _).trans (min_le_right _ _)
  have hη : EqOn a.η b.η (Iic T) := trace_unique_of_shared_prefix
    (N30_1PastGeometry.geometricTo_mono hga hTa)
    (N30_1PastGeometry.geometricTo_mono hgb hTb) hU
  have hAB : A=B := by
    apply le_antisymm
    · by_contra! h
      have hBt : B<t := h.trans_le (min_le_left (t:ℝ) _)
      have hBe : B=b.exitTime V := by
        dsimp [B] at hBt ⊢
        exact min_eq_right (by
          by_contra! hh
          rw [min_eq_left hh.le] at hBt
          exact (lt_irrefl _ hBt))
      have hBa : b.exitTime V<a.exitTime V := by rw [←hBe];exact h.trans_le (min_le_right (t:ℝ) _)
      have hT : T=B := min_eq_right h.le
      have he := hη (show b.exitTime V∈Iic T by rw [hT,hBe];exact mem_Iic.2 le_rfl)
      exact hb.1 (he ▸ ha.2.1 _ hBa)
    · by_contra! h
      have hAt : A<t := h.trans_le (min_le_left (t:ℝ) _)
      have hAe : A=a.exitTime V := by
        dsimp [A] at hAt ⊢
        exact min_eq_right (by
          by_contra! hh
          rw [min_eq_left hh.le] at hAt
          exact (lt_irrefl _ hAt))
      have hAb : a.exitTime V<b.exitTime V := by rw [←hAe];exact h.trans_le (min_le_right (t:ℝ) _)
      have hT : T=A := min_eq_left h.le
      have he := hη (show a.exitTime V∈Iic T by rw [hT,hAe];exact mem_Iic.2 le_rfl)
      exact ha.1 (he.symm ▸ hb.2.1 _ hAb)
  have hT : T=A := by dsimp [T];rw [←hAB,min_self]
  change (A,a.absolute A)=(B,b.absolute B)
  rw [←hAB]
  congr 1
  have hU' : (a.absolute A).U=(b.absolute A).U := by
    funext u
    exact hU (by change min A u≤T;rw [hT];exact min_le_left _ _)
  have hX' : (a.absolute A).X=(b.absolute A).X := by
    funext u
    exact hX (by change min A u≤T;rw [hT];exact min_le_left _ _)
  have hη' : (a.absolute A).η=(b.absolute A).η := by
    funext u
    exact hη (by change min A u≤T;rw [hT];exact min_le_left _ _)
  have he (e f : PlaneRay) (hU : e.U=f.U) (hX : e.X=f.X) (hη : e.η=f.η) : e=f := by
    cases e
    cases f
    congr
  exact he _ _ hU' hX' hη' 

end IGBlueprint.Lib.N22_1
