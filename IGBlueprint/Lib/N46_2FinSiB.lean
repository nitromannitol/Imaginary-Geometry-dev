import IGBlueprint.Lib.N46_2FinSiA

/-!
# Node 46.2: the visits do not see the field in the domain

`fam`, `pos`: the tested pairs and the positions of the rays as functions of the field. `ae_con`: a relation which holds on the sample
holds for almost every field. `Stay`: what adding a smooth function supported in the domain of the label `i` does to the labels before `i`:
all lifts move by one integer `k`, and nothing else changes (`stay`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

variable (p : Seed) (z : SeedList)

/-- The section `n` of the field. -/
def sec {r : ℝ} (g : WPField r) (n : ℤ) : PlaneField := shift g.rep (n * r)

def fam (g : WPField p.r) : Fam := fun c => regularPair p (sec g c.2.1) (deck c.2.2 (z c.1).log)

def pos (g : WPField p.r) : Pos := fun c =>
  ((regularArms p (sec g c.2.1) (deck c.2.2.1 (z c.1).log)).1.pos (c.2.2.2 : ℝ),
    (regularArms p (sec g c.2.1) (deck c.2.2.1 (z c.1).log)).2.pos (c.2.2.2 : ℝ))

variable {p}

theorem aem_fam (hp : p.good) (hq : p.q < 4) : AEMeasurable (fam p z) (wpField p.r) :=
  aemeasurable_pi_iff.2 fun c => (measStep p hp hq (deck c.2.2 (z c.1).log) c.2.1).1

theorem aem_pos (hp : p.good) (hq : p.q < 4) : AEMeasurable (pos p z) (wpField p.r) :=
  aemeasurable_pi_iff.2 fun c => ((measStep p hp hq (deck c.2.2.1 (z c.1).log) c.2.1).2.1 c.2.2.2).1.prodMk
    ((measStep p hp hq (deck c.2.2.1 (z c.1).log) c.2.1).2.1 c.2.2.2).2

/-- **From the sample to the field.** -/
theorem ae_con (R : Rdr) (hp : p.good) (hq : p.q < 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → WPField p.r}
    (hl : HasLawOn P h (wpField p.r)) (hc : ∀ᵐ x ∂P, R.Con (fam p z (h x)) (pos p z (h x))) :
    ∀ᵐ g ∂wpField p.r, R.Con (fam p z g) (pos p z g) := by
  have h1 := ((aem_fam z hp hq).prodMk (aem_pos z hp hq)).nullMeasurableSet_preimage R.meas_con
  rw [← hl.2] at h1 ⊢
  exact (Measure.map_apply₀ hl.1 (NullMeasurableSet.compl h1)).trans hc

/-- The two rays of a pair stay in a closed set when they do so at rational times. -/
theorem arms_closed {a b : ℝ → ℂ} (ha : Continuous a) (hb : Continuous b) {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ q : ℚ, a q ∉ U ∧ b q ∉ U) : closure (range a ∪ range b) ⊆ Uᶜ := by
  refine closure_minimal (union_subset ?_ ?_) hU.isClosed_compl
  · rintro _ ⟨t, rfl⟩
    exact (Rat.denseRange_cast (𝕜 := ℝ)).induction_on t (hU.isClosed_compl.preimage ha) fun q => (h q).1
  · rintro _ ⟨t, rfl⟩
    exact (Rat.denseRange_cast (𝕜 := ℝ)).induction_on t (hU.isClosed_compl.preimage hb) fun q => (h q).2

/-- What adding `ψ` does to the labels before `i`. -/
structure Stay (R : Rdr) (i : ℕ) (ψ : PlaneTest) (g : WPField p.r) (k : ℤ) : Prop where
  rep : (add ψ g).rep = shift (g.rep + regular ⊤ ψ) (k * p.r)
  ev : ∀ j, R.pr i (fam p z g) j → fam p z (add ψ g) ∈ R.ev j
  su : ∀ j n, R.pr i (fam p z g) j → R.su j n (fam p z (add ψ g)) = R.su j (n + k) (fam p z g)
  dom : ∀ j, R.pr i (fam p z g) j → R.dom j (fam p z (add ψ g)) = R.dom j (fam p z g)
  pr : ∀ j l, R.pr i (fam p z g) j → R.pr i (fam p z g) l → R.pr l (fam p z g) j → R.pr l (fam p z (add ψ g)) j

theorem sec_add {ψ : PlaneTest} {g : WPField p.r} {k : ℤ} (h : (add ψ g).rep = shift (g.rep + regular ⊤ ψ) (k * p.r)) (n : ℤ) :
    sec (add ψ g) n = sec g (n + k) + regular ⊤ ψ := by
  unfold sec
  rw [h, shift_add_reg, shift_add_reg, N25_2Pin.shift_shift]
  congr 2; push_cast; ring

theorem stay (R : Rdr) (hp : p.good) (hq : p.q < 4) (hC : ∀ᵐ g ∂wpField p.r, R.Con (fam p z g) (pos p z g)) (i : ℕ) (ψ : PlaneTest) :
    ∀ᵐ g ∂wpField p.r, fam p z g ∈ R.ev i → tsupport ψ ⊆ points (R.dom i (fam p z g)) → ∃ k, Stay z R i ψ g k := by
  have hr := N21_2.seed_r_pos hp
  have hloc : ∀ᵐ g ∂wpField p.r, ∀ (j : ℕ) (n m : ℤ),
      let a := regularArms p (sec g n) (deck m (z j).log)
      Disjoint (closure (range a.1.pos ∪ range a.2.pos)) (tsupport ψ) →
        regularPair p (sec g n + regular ⊤ ψ) (deck m (z j).log) = regularPair p (sec g n) (deck m (z j).log) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun m => locStep p hp hq (deck m (z j).log) n ψ
  have hcont : ∀ᵐ g ∂wpField p.r, ∀ (j : ℕ) (n m : ℤ), Continuous (regularArms p (sec g n) (deck m (z j).log)).1.pos ∧
      Continuous (regularArms p (sec g n) (deck m (z j).log)).2.pos :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun m => (measStep p hp hq (deck m (z j).log) n).2.2
  filter_upwards [hloc, hcont, hC, ae_add hr ψ hC] with g h1 h2 h3 h4 hi hψ
  obtain ⟨k, hk⟩ := rep_add hr ψ g
  refine ⟨k, ?_⟩
  set y := fam p z g with hy
  set y' := fam p z (add ψ g) with hy'
  -- the pair of a label before `i`, at its own lift
  have key : ∀ j n, R.pr i y j → y' (j, n, R.ch j y + (n + k)) = R.su j (n + k) y := fun j n hj => by
    show regularPair p (sec (add ψ g) n) (deck _ (z j).log) = regularPair p (sec g (n + k)) (deck _ (z j).log)
    rw [sec_add hk]
    refine h1 j (n + k) _ (Set.disjoint_left.2 fun w hw hw' => ?_)
    exact arms_closed (h2 j (n + k) _).1 (h2 j (n + k) _).2 (R.dom i y).isOpen (fun q => h3.off i j (n + k) q hi hj) hw (hψ hw')
  have hev : ∀ j, R.pr i y j → y' ∈ R.ev j ∧ R.ch j y' = R.ch j y + k := fun j hj => by
    have a1 : R.hit j (R.ch j y + (0 + k)) (y' (j, 0, R.ch j y + (0 + k))) = true := by
      rw [key j 0 hj]
      exact (h3.one j (0 + k) _).2 ⟨hj.1, rfl⟩
    obtain ⟨a2, a3⟩ := (h4.one j 0 _).1 a1
    exact ⟨a2, by linarith⟩
  have hsu : ∀ j n, R.pr i y j → R.su j n y' = R.su j (n + k) y := fun j n hj => by
    rw [← key j n hj]
    show y' (j, n, R.ch j y' + n) = _
    rw [(hev j hj).2, show R.ch j y + k + n = R.ch j y + (n + k) by ring]
  refine ⟨hk, fun j hj => (hev j hj).1, hsu, fun j hj => ?_, fun j l hj hl hlj => ⟨(hev j hj).1, ?_⟩⟩
  · show R.read j (R.su j 0 y') = _
    rw [hsu j 0 hj]; exact h3.rd j _ hj.1
  · rw [hsu j 0 hj, hsu l 0 hl]
    exact (h3.lo l j _ hl.1 hj.1).2 hlj.2

end IGBlueprint.Lib.N46_2Fin
