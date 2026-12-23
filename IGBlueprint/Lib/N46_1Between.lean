import IGBlueprint.Lib.N46_1Cover
import IGBlueprint.Lib.N46_1Ground

/-! 46.1, the covering step of the joining: a fixed point lies strictly inside the walls of the field turned by
some number of half turns. Those walls are the origin rays of the angles `π/2 + kπ` and `π/2 + (k+1)π` of the
field itself. The point lies on none of these rays; it is above one of low index and below one of high index, so
two consecutive rays have it between them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

/-! ### Deck moves -/

private theorem deck_eq_add (j : ℤ) (w : ℂ) : deck j w = w + deck j 0 := by simp [deck]

private theorem deck_zero_eq (j : ℤ) : deck j 0 = ((deck j 0).im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [deck, fullTurn]

/-- A deck move carries the components of the complement of a path to those of the moved path. -/
private theorem mem_component_deck {f : ℝ → ℂ} {j : ℤ} {u x : ℂ}
    (h : deck j u ∈ connectedComponentIn (range fun t => deck j (f t))ᶜ (x + deck j 0)) :
    u ∈ connectedComponentIn (range f)ᶜ x := by
  set F : Set ℂ := (range fun t => deck j (f t))ᶜ with hF
  have hx : x + deck j 0 ∈ F := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at h
    exact h
  set e : ℂ ≃ₜ ℂ := Homeomorph.addRight (-(deck j 0)) with he
  have heF : e '' F = (range f)ᶜ := by
    rw [hF, image_compl_eq e.bijective, ← range_comp]
    have hc : (⇑e ∘ fun t => deck j (f t)) = f := by
      funext t
      show deck j (f t) + -(deck j 0) = f t
      rw [deck_eq_add j (f t), add_neg_cancel_right]
    rw [hc]
  have hex : e (x + deck j 0) = x := by
    show x + deck j 0 + -(deck j 0) = x
    rw [add_neg_cancel_right]
  have heu : e (deck j u) = u := by
    show deck j u + -(deck j 0) = u
    rw [deck_eq_add j u, add_neg_cancel_right]
  have hmem : e (deck j u) ∈ e '' connectedComponentIn F (x + deck j 0) := mem_image_of_mem _ h
  rwa [e.image_connectedComponentIn hx, heF, hex, heu] at hmem

private theorem mem_downSet_deck {f : ℝ → ℂ} {j : ℤ} {u : ℂ} (h : deck j u ∈ downSet fun t => deck j (f t)) :
    u ∈ downSet f := by
  have ht : Tendsto (fun y : ℝ => y + (deck j 0).im) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  show ∀ᶠ y : ℝ in atBot, u ∈ connectedComponentIn (range f)ᶜ (y * Complex.I)
  filter_upwards [ht.eventually h] with y hy
  refine mem_component_deck (j := j) ?_
  have e : ((y + (deck j 0).im : ℝ) : ℂ) * Complex.I = (y : ℂ) * Complex.I + deck j 0 := by
    conv_rhs => rw [deck_zero_eq j]
    push_cast; ring
  rwa [e] at hy

private theorem mem_upSet_deck {f : ℝ → ℂ} {j : ℤ} {u : ℂ} (h : deck j u ∈ upSet fun t => deck j (f t)) :
    u ∈ upSet f := by
  have ht : Tendsto (fun y : ℝ => y + (deck j 0).im) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  show ∀ᶠ y : ℝ in atTop, u ∈ connectedComponentIn (range f)ᶜ (y * Complex.I)
  filter_upwards [ht.eventually h] with y hy
  refine mem_component_deck (j := j) ?_
  have e : ((y + (deck j 0).im : ℝ) : ℂ) * Complex.I = (y : ℂ) * Complex.I + deck j 0 := by
    conv_rhs => rw [deck_zero_eq j]
    push_cast; ring
  rwa [e] at hy

/-! ### Origin rays -/

private theorem originRay_eq_of_shift {p : Seed} {θ θ' : ℝ} {h h' : PlaneField}
    (e : shift h (θ * p.σ) = shift h' (θ' * p.σ)) : originRay p θ h = originRay p θ' h' := by
  unfold originRay
  rw [e]

/-- The sheet `0` of a ray whose lift is moved by `j` is the moved sheet. -/
private theorem pos_addIndex (p : Seed) (θ θ' : ℝ) (e : PlaneRay) (j : ℤ) :
    (sheets p θ (e.addIndex j).sequence 0).pos = fun t => deck j ((sheets p θ' e.sequence 0).pos t) := by
  funext t
  have h : Ray.logPath ⊤ (e.addIndex j).sequence t = deck j (Ray.logPath ⊤ e.sequence t) :=
    N29_1.tipLog_addIndex (e := Ray.atClock ⊤ e.sequence t) j t
  show deck 0 (Ray.logPath ⊤ (e.addIndex j).sequence t) = deck j (deck 0 (Ray.logPath ⊤ e.sequence t))
  rw [h, N29_1.deck_deck, N29_1.deck_deck, add_comm]

/-! ### The covering -/

/-- **J3.** A fixed point lies strictly inside the walls of the field turned by some number of half turns. -/
theorem ae_between (K : ℝ) (p : Seed) (hp : p.sector K) (u : ℂ) :
    ∀ᵐ x ∂wpField p.r, ∃ k : ℤ, stripInside p u (shift x.rep ((k : ℝ) * (π * p.σ))) := by
  have hg : p.good := hp.2.2.1
  have hq : p.q < 4 := N40_2Rep.sector_q_lt hp
  have hσ : 0 < p.σ := σ_pos hg hq
  have hr : 0 < p.r := N21_2.seed_r_pos hg
  have hπσ : 0 < π * p.σ := mul_pos Real.pi_pos hσ
  set φ : ℤ → ℝ := fun k => π / 2 + k * π with hφ
  set ρ : ℤ → PlaneField → ℝ → ℂ := fun k h => N40_3Fin.wl p (φ k) h with hρ
  -- the rays are proper lines which miss the point
  have hlines : ∀ᵐ x ∂wpField p.r, ∀ k : ℤ, ProperLine (ρ k x.rep) := by
    rw [ae_all_iff]
    intro k
    obtain ⟨V, -, hV⟩ := exists_wall_reader hg hq (φ k)
    exact hV.mono fun x hx => hx.1
  have hoff : ∀ᵐ x ∂wpField p.r, ∀ k : ℤ, u ∉ range (ρ k x.rep) := by
    rw [ae_all_iff]
    intro k
    exact (ae_off_wall hg hq (φ k) (Complex.exp u) (Complex.exp_ne_zero u)).mono fun x hx => hx u rfl
  have hshift : ∀ᵐ x ∂wpField p.r, ∀ k m : ℤ,
      originRay p (φ k) (shift x.rep ((m : ℝ) * p.r)) = (originRay p (φ k) x.rep).addIndex m := by
    rw [ae_all_iff]
    exact fun k => originRay_shift hg hq (φ k)
  -- the turned field, seen through its representative
  have hwl : ∀ (c : ℝ) (k : ℤ), c = (k : ℝ) * (π * p.σ) → ∀ x : WPField p.r, ∀ j : ℤ,
      (x.raise c).rep = shift x.rep (c + j * p.r) →
      (∀ m : ℤ, originRay p (φ k) (shift x.rep ((m : ℝ) * p.r)) = (originRay p (φ k) x.rep).addIndex m) →
      N40_3Fin.wl p (π / 2) (x.raise c).rep = fun t => deck j (ρ k x.rep t) := by
    intro c k hc x j hrep hs
    have e : originRay p (π / 2) (x.raise c).rep = (originRay p (φ k) x.rep).addIndex j := by
      rw [← hs j]
      refine originRay_eq_of_shift ?_
      rw [hrep, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
      congr 1
      rw [hc, hφ]
      ring
    show (sheets p (π / 2) (originRay p (π / 2) (x.raise c).rep).sequence 0).pos = _
    rw [e]
    exact pos_addIndex p (π / 2) (φ k) _ j
  -- far out in the upward direction the point is below the ray
  have hdown : ∀ᵐ x ∂wpField p.r, ∃ n : ℕ, u ∈ downSet (ρ ((n : ℤ) + 1) x.rep) := by
    set c : ℕ → ℝ := fun n => (((n : ℤ) + 1 : ℤ) : ℝ) * (π * p.σ) with hc
    choose j hrep _ hj using fun (n : ℕ) (x : WPField p.r) => raise_rep hg (c n) x
    have hjM : ∀ M : ℤ, ∃ n, ∀ x, j n x ≤ M := by
      intro M
      obtain ⟨n, hn⟩ := exists_nat_ge (((-M : ℤ) : ℝ) * p.r / (π * p.σ))
      refine ⟨n, fun x => (hj n x).trans ?_⟩
      have h1 : ((-M : ℤ) : ℝ) * p.r ≤ n * (π * p.σ) := (div_le_iff₀ hπσ).1 hn
      have h2 : (-M : ℤ) ≤ ⌊c n / p.r⌋ := by
        rw [Int.le_floor, le_div_iff₀ hr]
        refine h1.trans ?_
        simp only [hc]
        push_cast
        nlinarith
      omega
    filter_upwards [ae_cover_down hg hq (π / 2) u c j hjM, hshift] with x hx hs
    obtain ⟨n, hn⟩ := hx
    rw [hwl (c n) ((n : ℤ) + 1) rfl x (j n x) (hrep n x) (hs _)] at hn
    exact ⟨n, mem_downSet_deck hn⟩
  -- far out in the downward direction the point is above the ray
  have hup : ∀ᵐ x ∂wpField p.r, ∃ n : ℕ, u ∈ upSet (ρ (-(n : ℤ)) x.rep) := by
    set c : ℕ → ℝ := fun n => ((-(n : ℤ) : ℤ) : ℝ) * (π * p.σ) with hc
    choose j hrep hj _ using fun (n : ℕ) (x : WPField p.r) => raise_rep hg (c n) x
    have hjM : ∀ M : ℤ, ∃ n, ∀ x, M ≤ j n x := by
      intro M
      obtain ⟨n, hn⟩ := exists_nat_ge (((M + 1 : ℤ) : ℝ) * p.r / (π * p.σ))
      refine ⟨n, fun x => le_trans ?_ (hj n x)⟩
      have h1 : ((M + 1 : ℤ) : ℝ) * p.r ≤ n * (π * p.σ) := (div_le_iff₀ hπσ).1 hn
      have h2 : ⌊c n / p.r⌋ ≤ -(M + 1) := by
        have h3 : c n / p.r ≤ ((-(M + 1) : ℤ) : ℝ) := by
          rw [div_le_iff₀ hr]
          simp only [hc]
          push_cast at h1 ⊢
          nlinarith
        exact_mod_cast (Int.floor_le _).trans h3
      omega
    filter_upwards [ae_cover_up hg hq (π / 2) u c j hjM, hshift] with x hx hs
    obtain ⟨n, hn⟩ := hx
    rw [hwl (c n) (-(n : ℤ)) rfl x (j n x) (hrep n x) (hs _)] at hn
    exact ⟨n, mem_upSet_deck hn⟩
  filter_upwards [hlines, hoff, hdown, hup] with x hl ho hd hu
  obtain ⟨n, hn⟩ := hd
  obtain ⟨m, hm⟩ := hu
  have hstep : ∃ k : ℤ, u ∈ upSet (ρ k x.rep) ∧ u ∈ downSet (ρ (k + 1) x.rep) := by
    by_contra hnot
    have hall : ∀ k : ℤ, -(m : ℤ) ≤ k → u ∈ upSet (ρ k x.rep) := by
      intro k hk
      induction k, hk using Int.le_induction with
      | base => exact hm
      | succ k _ ih =>
        have hcov := (hl (k + 1)).sides'.2.2.2.1
        have h1 : u ∈ upSet (ρ (k + 1) x.rep) ∪ downSet (ρ (k + 1) x.rep) := by
          rw [hcov]; exact ho (k + 1)
        exact h1.resolve_right fun h => hnot ⟨k, ih, h⟩
    exact disjoint_left.1 (hl ((n : ℤ) + 1)).sides'.2.2.1 (hall _ (by omega)) hn
  obtain ⟨k, h1, h2⟩ := hstep
  refine ⟨k, ?_⟩
  have e1 : originRay p (π / 2) (shift x.rep ((k : ℝ) * (π * p.σ))) = originRay p (φ k) x.rep := by
    refine originRay_eq_of_shift ?_
    rw [N25_2Pin.shift_shift]
    congr 1
    rw [hφ]
    ring
  have e2 : originRay p (3 * π / 2) (shift x.rep ((k : ℝ) * (π * p.σ))) = originRay p (φ (k + 1)) x.rep := by
    refine originRay_eq_of_shift ?_
    rw [N25_2Pin.shift_shift]
    congr 1
    simp only [hφ]
    push_cast
    ring
  show u ∈ sectorInterior p ((originRay p (π / 2) (shift x.rep ((k : ℝ) * (π * p.σ)))).sequence,
    (originRay p (3 * π / 2) (shift x.rep ((k : ℝ) * (π * p.σ)))).sequence)
  rw [e1, e2]
  exact ⟨h1, h2⟩

end IGBlueprint.Lib.N46_1
