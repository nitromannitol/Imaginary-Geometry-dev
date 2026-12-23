import IGBlueprint.Lib.N40_4FinObz
import IGBlueprint.Lib.N40_4FinStt

/-!
# Node 40.4: one good field of a fibre of the own record

`Gp`: the good fields `h` of the fibre of the field `h₀`. `Pk`: what is known of one of them, with a common chart `G` and argument `B`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_7Fin (Fine LiftOK)
open IGBlueprint.Lib.N29_8Fin (Run runPath Cross)
open IGBlueprint.Lib.N29_8Geo (timesIn posIn)
open IGBlueprint.Lib.N42_1Fin (Conf Geo)
open IGBlueprint.Lib.N42_4Fin (sta ins Fair Crs crs_of)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {n i m : ℕ} {T : ℕ → OwnTest} {h h' : PlaneField} {σ : ℕ → ℝ} {b : Eh}

/-- The good fields of a fibre. -/
structure Gp (u : StrictPlan) (p : Seed) (d : Walls) (l : Lens) (T : ℕ → OwnTest) (n i : ℕ) (b : Eh) (σ : ℕ → ℝ) (c : SwitchState) (h : PlaneField) : Prop where
  gd : Gd u p d l T h
  bf : before u p l h = n
  bg : beforeGap u p l h = b
  arv : Arv u p l T i h
  tm : ∀ j < i, chT u p h (n + j) = σ j
  eq : Eqs (own u p l h T i) c

/-- The held ray. -/
abbrev hr (u : StrictPlan) (p : Seed) (N : ℕ) (h : PlaneField) : PlaneRay := (run (cut u N) p h).e

variable {c : SwitchState}

/-- The held rays of a fibre have the same past. -/
theorem Gp.eta (hu : u.valid) (hv : l.valid) (H : Gp u p d l T n (m + 1) b σ c h) (H' : Gp u p d l T n (m + 1) b σ c h') :
    EqOn (hr u p (n + (m + 1)) h).η (hr u p (n + (m + 1)) h').η (Iic (σ m)) := by
  have key : ∀ {h}, Gp u p d l T n (m + 1) b σ c h → EqOn (hr u p (n + (m + 1)) h).η (run u p h).e.η (Iic (σ m)) := by
    intro h H t ht
    obtain ⟨S, S', C⟩ := crs_of hv H.gd.nic.full.1.hb H.gd.nic.full.2
    obtain ⟨h1, h2, h3⟩ := (mark_at hu H.gd.nic.full.1 C (j := m) H.arv.le)
    have hbf := H.bf
    subst hbf
    refine ((cut_pre u hu (before u p l h + (m + 1)) (σ m) fun x hx => ?_) t ht).2.2.symm
    obtain ⟨hx', rfl⟩ := List.getElem?_eq_some_iff.1 hx
    rw [← H.tm m (Nat.lt_succ_self m), chT_eq h1]
    exact List.pairwise_iff_getElem.1 (N42_4Fin.stg u hu).sorted _ _ _ _ (by omega)
  intro t ht
  rw [key H ht, key H' ht]
  have h1 := (rec_times hu hv H.gd.nic H'.gd.nic (H.bg.trans H'.bg.symm) H.arv.le H'.arv.le (H.arv.rc _ le_rfl) (H'.arv.rc _ le_rfl)
    (H.eq.past.trans H'.eq.past.symm)).2
  rw [H.bf, H.tm m (Nat.lt_succ_self m)] at h1
  exact h1 ht

/-- A point of the gap which is a point of the ray. -/
theorem vis {φ : ℝ} {e : PlaneRay} (R : N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)) {w : ℂ} (hw : w ∈ H) {r : ℝ}
    (hr : Complex.exp (l.liftMap w) = e.η r) : r ∈ timesIn l e ∧ posIn l e r = w := by
  have hw' : w ∈ closure H \ {0} := ⟨subset_closure hw, fun e => by
    rw [mem_singleton_iff.1 e] at hw; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)⟩
  rw [← R.cross.fine.exp r, Complex.exp_eq_exp_iff_exists_int] at hr
  obtain ⟨k, hk⟩ := hr
  have h0 : k = 0 := by
    by_contra h0
    exact R.cross.sep w hw r k h0 (by rw [hk]; ring)
  rw [h0, Int.cast_zero, zero_mul, add_zero] at hk
  have h1 : r ∈ timesIn l e := ⟨w, hw', hk⟩
  exact ⟨h1, R.cross.injL (Function.invFunOn_mem h1) hw' ((Function.invFunOn_eq h1).trans hk.symm)⟩

/-- What is known of a good field: the crossing of the held ray and its tail in the chart of the own state. -/
structure Pk (e : PlaneRay) (p : Seed) (l : Lens) (i : ℕ) (σ : ℕ → ℝ) (c : SwitchState) (G : ℂ → ℂ) (B : ℂ → ℝ) (W : ℝ≥0 → ℝ) (Z' : ℝ → ℂ) : Prop where
  runs : ∃ φ, N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)
  geo : Geo c.chart c.past
  conf : Conf G
  chart : ∀ z ∈ H, c.chart (pt z) = pt (G z)
  cont : ContinuousOn B H
  lif : IGBlueprint.Lift H G fun z => -B z
  fro : Fro G c.past.trace
  mem : ∀ j < i, σ j ∈ timesIn l e
  mono : ∀ j < i, ∀ r < j, σ r < σ j
  past0 : i = 0 → c.past.trace = {pt 0}
  past : ∀ m, i = m + 1 → c.past.trace = insert (pt 0) ((fun r => pt (posIn l e r)) '' (timesIn l e ∩ Iic (σ m)))
  drv : (runPath (timesIn l e) (posIn l e)).driven W
  run : Run (aft (timesIn l e) σ i) Z'
  zip : ∀ s ∈ aft (timesIn l e) σ i, c.chart (pt (Z' s)) = pt (posIn l e s)
  rel : ∀ s ∈ aft (timesIn l e) σ i, ∀ W', (runPath (aft (timesIn l e) σ i) Z').driven W' →
    Tl (runPath (timesIn l e) (posIn l e)) (N29_8Fin.ck (timesIn l e) (posIn l e) s).toNNReal (runPath (aft (timesIn l e) σ i) Z')
      (N29_8Fin.ck (aft (timesIn l e) σ i) Z' s).toNNReal G B
      (W (N29_8Fin.ck (timesIn l e) (posIn l e) s).toNNReal - W' (N29_8Fin.ck (aft (timesIn l e) σ i) Z' s).toNNReal)
  zero : i = 0 → G = id ∧ B = (fun _ => 0) ∧ Z' = posIn l e

theorem aft_congr {I : Set ℝ} {σ' : ℕ → ℝ} (h : ∀ j < i, σ' j = σ j) : aft I σ' i = aft I σ i := by
  ext t
  exact and_congr Iff.rfl ⟨fun a r hr => by rw [← h r hr]; exact a r hr, fun a r hr => by rw [h r hr]; exact a r hr⟩

/-- **The facts on a good field.** -/
theorem Gp.pk (hu : u.valid) (hl : l.occupied p d) (hw : LineP (wallLines p d).1) (H : Gp u p d l T n i b σ c h) :
    ∃ W Z', Pk (hr u p (n + i) h) p l i σ c (acc p.q (ins u T n) (l.field p 0 h) i).1 (acc p.q (ins u T n) (l.field p 0 h) i).2 W Z' := by
  have hbf := H.bf
  subst hbf
  have hf := H.gd.fine (before u p l h + i)
  have P := pcs_of hu hl H.gd.nic H.gd.fair hf hw H.arv.le H.arv.rc
  have R := (H.gd.nic.btw (before u p l h + i)).runs hf hw hl
  obtain ⟨W, hW⟩ := exists_driver R.run
  obtain ⟨h1, h2, Z₁, h3⟩ := chain P hW i le_rfl
  have hs := P.fair.sound P.live
  have ec := H.eq.chart
  have ep := H.eq.past
  rw [own_sta] at ec ep
  have ea := aft_congr (I := timesIn l (hr u p (before u p l h + i) h)) H.tm
  have h0 : ∃ Z', Tlw (sta p.q (ins u T (before u p l h)) (l.field p 0 h) i) (acc p.q (ins u T (before u p l h)) (l.field p 0 h) i).1
      (acc p.q (ins u T (before u p l h)) (l.field p 0 h) i).2 (timesIn l (hr u p (before u p l h + i) h)) (posIn l (hr u p (before u p l h + i) h)) W
      (aft (timesIn l (hr u p (before u p l h + i) h)) (fun j => chT u p h (before u p l h + j)) i) Z' ∧
        (i = 0 → Z' = posIn l (hr u p (before u p l h + i) h)) := by
    by_cases hi : i = 0
    · subst hi
      exact ⟨_, by rw [aft_zero]; exact Tlw.start p.q _ _ R.run hW, fun _ => rfl⟩
    · exact ⟨Z₁, h3, fun h => absurd h hi⟩
  obtain ⟨Z', h3, h5⟩ := h0
  rw [ea] at h3
  refine ⟨W, Z', ⟨⟨_, R⟩, by rw [← ec, ← ep]; exact hs.1, h1.conf, by rw [← ec]; exact h1.f, h1.cont, h1.lif, by rw [← ep]; exact h2,
    fun j hj => by rw [← H.tm j hj]; exact P.mem j hj, fun j hj r hr => by rw [← H.tm j hj, ← H.tm r (hr.trans hj)]; exact P.mono j hj r hr, ?_, ?_, hW,
    h3.run, by rw [← ec]; exact h3.zip, h3.rel, ?_⟩⟩
  · rintro rfl
    rw [← ep]
    show (Curve.const (realPt 0)).trace = _
    rw [const_trace]; simp [realPt]
  · rintro m rfl
    rw [← ep, ← H.tm m (Nat.lt_succ_self m)]
    exact P.past m (Nat.lt_succ_self m)
  · intro hi
    refine ⟨?_, ?_, h5 hi⟩ <;> subst hi <;> rfl

end IGBlueprint.Lib.N40_4Fin
