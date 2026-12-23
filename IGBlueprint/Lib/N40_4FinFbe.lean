import IGBlueprint.Lib.N40_4FinPtr
import IGBlueprint.Lib.N40_4FinAry
import IGBlueprint.Lib.N40_4FinGen
import IGBlueprint.Lib.N40_4FinOgr
import IGBlueprint.Lib.N40_4FinOgf

/-!
# Node 40.4: facts for the graph statement in one fibre

`Gp.erl`: a time of the held ray in the gap is after the entry. `Gp.er_same`: the past at the last change is the same on the fibre.
`acc_const`: the chart of the own state is the same on the fibre.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_8Fin (Run runPath)
open IGBlueprint.Lib.N29_8Geo (timesIn posIn)
open IGBlueprint.Lib.N42_4Fin (Crs crs_of ck_mem ck_lt before_some not_end packed_ck sta ins Fair)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {n i m : ℕ} {T : ℕ → OwnTest} {h h' : PlaneField} {σ : ℕ → ℝ} {b : Eh} {c : SwitchState}
  {G : ℂ → ℂ} {B : ℂ → ℝ} {W : ℝ≥0 → ℝ} {Z' : ℝ → ℂ} {q : ℝ}

/-- **A time of the held ray in the gap is after the entry.** -/
theorem Gp.erl (hu : u.valid) (hl : l.occupied p d) (H : Gp u p d l T n i b σ c h) (hq : q ∈ timesIn l (hr u p (n + i) h)) :
    Erl (n + i) q b := by
  have hv := hl.1.1
  have N := H.gd.nic
  have hbf := H.bf
  subst hbf
  obtain ⟨S, S', R, R', L⟩ := loc_of hu hv N.btw N.crs H.arv.le
  have h1 := ((cr_times (N.btw _) hl L.C' q).1.1 hq).1
  rw [← H.bg]
  rcases L.C.entry_time with ⟨h2, -⟩ | ⟨s, h2, h3⟩
  · intro y hy
    unfold beforeGap at hy
    rw [if_pos h2] at hy
    exact absurd hy (by simp)
  · rw [before_some N.full.1 (not_end h3) h3]
    rintro y hy
    obtain rfl := Option.some.inj hy
    refine ⟨ck_lt.2.lt_iff_lt.1 (h2 ▸ h1), ?_⟩
    have h4 : ((run u p h).stages.filter fun x => decide (N42_4Fin.ck x.2 ≤ S)) = (run u p h).stages.filter fun x => decide (x.2 ≤ s) :=
      List.filter_congr fun x _ => decide_eq_decide.2 (by rw [h2]; exact ck_lt.2.le_iff_le)
    show ((run u p h).stages.filter fun x => decide (x.2 ≤ s)).length ≤ _
    rw [← h4, ← before_len N.full.1.hb L.C]
    exact Nat.le_add_right _ _

theorem er_congr {e e' : PlaneRay} (h : EqOn e.η e'.η (Iic (σ m))) : Er (m + 1) σ e = Er (m + 1) σ e' := by
  have h1 : e.trace (σ m) = e'.trace (σ m) := by
    unfold PlaneRay.trace
    rw [h.image_eq]
  unfold Er
  rw [if_neg (Nat.succ_ne_zero m), if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel, h1]

/-- The past at the last change is the same on the fibre. -/
theorem Gp.er_same (hu : u.valid) (hv : l.valid) (H : Gp u p d l T n i b σ c h) (H' : Gp u p d l T n i b σ c h') :
    Er i σ (hr u p (n + i) h) = Er i σ (hr u p (n + i) h') := by
  cases i with
  | zero => unfold Er; rw [if_pos rfl, if_pos rfl]
  | succ m => exact er_congr (H.eta hu hv H')

theorem Gp.sta_live (H : Gp u p d l T n i b σ c h) : (sta p.q (ins u T n) (l.field p 0 h) i).done = false := by
  have := H.arv.live
  rwa [own_sta, H.bf] at this

theorem Gp.sta_eq (H : Gp u p d l T n i b σ c h) : Eqs (sta p.q (ins u T n) (l.field p 0 h) i) c := by
  have := H.eq
  rwa [own_sta, H.bf] at this

theorem Gp.fair (H : Gp u p d l T n i b σ c h) : Fair p.q (ins u T n) (l.field p 0 h) := by
  have := H.gd.fair
  rwa [H.bf] at this

/-- The chart of the own state is the same on the fibre. -/
theorem Gp.acc_const (H : Gp u p d l T n i b σ c h) {g : HField} (hF : Fair p.q (ins u T n) g) (hg : g ∈ Alv p.q (ins u T n) i)
    (E : Eqs (sta p.q (ins u T n) g i) c) : acc p.q (ins u T n) g i = acc p.q (ins u T n) (l.field p 0 h) i :=
  acc_same hF H.fair hg H.sta_live (E.record.trans H.sta_eq.record.symm) i le_rfl

/-- The points of the tail are off the past. -/
theorem Pk.off (P : Pk (hr u p (n + i) h) p l i σ c G B W Z') {s : ℝ} (hs : s ∈ aft (timesIn l (hr u p (n + i) h)) σ i) :
    pt (posIn l (hr u p (n + i) h) s) ∉ c.past.trace := by
  obtain ⟨φ, R⟩ := P.runs
  have hne : pt (posIn l (hr u p (n + i) h) s) ≠ pt 0 := fun h => (R.run.mem s hs.1).2 (OnePoint.coe_injective h)
  cases i with
  | zero => rw [P.past0 rfl]; exact hne
  | succ m =>
    rw [P.past m rfl]
    rintro (h | ⟨r, ⟨h1, h2⟩, h3⟩)
    · exact hne h
    · have h4 := R.run.inj h1 hs.1 (OnePoint.coe_injective h3)
      exact absurd (hs.2 m (Nat.lt_succ_self m)) (not_lt.2 (h4 ▸ h2))

theorem off_closed {e : PlaneRay} (hW : IsClosed (offW d p)ᶜ) (hg : e.generated) (t : ℝ) : IsClosed (offW d p \ e.trace t)ᶜ := by
  rw [sdiff_eq, compl_inter, compl_compl]
  exact hW.union ((N24_3Fin.hull_trace (hg _) le_rfl).comp).isClosed

end IGBlueprint.Lib.N40_4Fin
