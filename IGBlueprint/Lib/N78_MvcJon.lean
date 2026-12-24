import IGBlueprint.Lib.N78_MvcDet
import IGBlueprint.Lib.N78_MvaTrf

/-!
# Node 78.1, `ContSidesStep`: the seed line and its continuation at the landing point

`join_seed`: the side of the seed line next to the chosen corner is the near bank of the slit, where the mean of the slit has the value `-lam` (right corner) or
`lam` (left corner); so it is a wall of the slit, and the values of the chord at its start (`WideSides.start`) give the integer. The integer along the whole run
of the seed line comes from `SideValues` of the seed line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_7Fin (Slit)

variable {q : ℝ} {L : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ} {σ : Side} {c : Curve} {g g' : ℂ → ℝ} {φ φ' : ℂ → ℂ} {a a' : ℂ → ℝ} {s t u v x0 : ℝ} {τ : ℝ → ℝ}

/-- Along the seed line the chart in the slit is on the banks. -/
theorem Bk.bank (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') {r : ℝ} (hr : r ∈ Ioo s t) (hH : φ (r : ℂ) ∈ H)
    (hL : φ (r : ℂ) ∈ L.finiteTrace) : φ' (r : ℂ) = (((φ' (r : ℂ)).re : ℝ) : ℂ) ∧ (φ' (r : ℂ)).re + e σ ∈ Icc (e .left) (e .right) := by
  have h1 := B.real F hr (.inr hL)
  refine ⟨h1, by_contra fun h2 => ?_⟩
  have h3 := (B.bdry r hr).2
  rw [h1] at h3
  have h4 : N59_2Fin.hf L (((φ' (r : ℂ)).re + e σ : ℝ) : ℂ) = φ (r : ℂ) := OnePoint.coe_injective ((Fy_real F.S _ _).symm.trans h3)
  have h5 := (F.S.out_real h2).2
  rw [h4] at h5
  have h6 : 0 < (φ (r : ℂ)).im := hH
  rw [h5, Complex.ofReal_im] at h6
  exact lt_irrefl _ h6

/-- The value on a piece of the near bank. -/
theorem Bk.near_val (B : Bk L (e σ) c φ a s t φ' a') (F : Fr q L z x p e σ c g g') {n : ℤ}
    (h1 : ∀ r ∈ Ioo u v, Tendsto φ' (𝓝[H] (r : ℂ)) (𝓝[H] (((φ' (r : ℂ)).re : ℝ) : ℂ))) (h2 : ∀ r ∈ Ioo u v, Tendsto a' (𝓝[H] (r : ℂ)) (𝓝 (2 * π * (n : ℝ))))
    (h3 : ∀ r ∈ Ioo u v, (φ' (r : ℂ)).re ∈ uIoo (p - e σ) 0) : HasVal q g φ a u v (-σ.sign * lam q - 2 * π * chi q * (n : ℝ)) :=
  B.val F fun r hr => by
    have h4 := ((F.near _ (h3 r hr)).comp (h1 r hr)).sub ((h2 r hr).const_mul (chi q))
    rw [show -σ.sign * lam q - 2 * π * chi q * (n : ℝ) = -σ.sign * lam q - chi q * (2 * π * (n : ℝ)) by ring]
    exact h4

theorem val_eq {w w' : ℝ} (h : HasVal q g φ a s t w) (h' : HasVal q g φ a u v w') {r : ℝ} (hr : r ∈ Ioo s t) (hr' : r ∈ Ioo u v) : w = w' := by
  have := bot_real' r
  exact tendsto_nhds_unique (h r hr) (h' r hr')

theorem join_seed (F : Fr q L z x p e σ c g g') (hL : SideValues q (TT L (e σ) c) g L 0) : JoinTie q (TT L (e σ) c) g L (c.map (Fy L (e σ))) L.finish := by
  intro φ a hch s x0 t h1 h2 hφ hx
  obtain ⟨z₀, c1, c2, c3, c4, c5⟩ := id hch
  constructor
  · rintro ⟨ρ, hρ, hρm⟩ hr
    obtain ⟨φ', a', B⟩ := enter_fwd F hch hφ h1.le h2 le_rfl hr
    obtain ⟨τ, t1, t2⟩ := B.fwd F h1.le le_rfl hr
    have h0 := B.zero_right F h1 h2 le_rfl hx t1 t2
    have hin : ∀ r ∈ Ioo s x0, r ∈ Ioo s t := fun r hr => ⟨hr.1, hr.2.trans h2⟩
    have hbk : ∀ r ∈ Ioo s x0, _ := fun r hr => B.bank F (hin r hr) (hρ.2 r hr).1 (N78_Mva.on_line Subset.rfl hρ hr)
    obtain ⟨m1, ⟨n, m2⟩, m3⟩ := B.mono le_rfl h1 h2.le fun r hr => (hbk r hr).1
    have hlim : Tendsto (fun r : ℝ => (φ' (r : ℂ)).re) (𝓝[Ioo s x0] x0) (𝓝 0) := by
      have := (Complex.continuous_re.tendsto _).comp (real_left B.cont h2 h1 le_rfl)
      rwa [h0] at this
    have hne : NeBot (𝓝[Ioo s x0] x0) := right_nhdsWithin_Ioo_neBot h1
    have hneg : ∀ r ∈ Ioo s x0, (φ' (r : ℂ)).re < 0 := fun r hr => by
      obtain ⟨r', r1, r2⟩ := exists_between hr.2
      have hr' : r' ∈ Ioo s x0 := ⟨hr.1.trans r1, r2⟩
      refine (m1 hr hr' r1).trans_le (ge_of_tendsto hlim ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds r2)] with y y1 y2 using (m1 hr' y1 y2).le
    cases σ with
    | left =>
      obtain ⟨y, y1, y2⟩ := exists_between h1
      exact absurd (hbk y ⟨y1, y2⟩).2.1 (not_le.2 (by linarith [hneg y ⟨y1, y2⟩]))
    | right =>
      have hp : p - e .right < 0 := sub_neg.2 F.S.mid.2
      obtain ⟨s', s1, s2⟩ := ((hlim.eventually (Ioi_mem_nhds hp)).and self_mem_nhdsWithin).exists
      have hs : Ioo s' x0 ⊆ Ioo s x0 := Ioo_subset_Ioo_left s2.1.le
      have hw : OnWall φ' a' s' x0 n := fun r hr => ⟨by rw [(hbk r (hs hr)).1, Complex.ofReal_im], m2 r (hs hr)⟩
      have v1 := B.val F ((F.wide.start φ' a' B.chart s' x0 t s2.2 h2 (cont_mono B.cont s2.1.le le_rfl) (zero_run F h0) n).1 hw (t1.fwd t2))
      have v2 : HasVal q g φ a s' x0 (-Side.right.sign * lam q - 2 * π * chi q * (n : ℝ)) :=
        B.near_val F (fun r hr => m3 r (hs hr)) (fun r hr => m2 r (hs hr)) fun r hr => by
          rw [uIoo_of_lt hp]
          exact ⟨lt_trans s1 (m1 s2 (hs hr) hr.1), hneg r (hs hr)⟩
      obtain ⟨k, v3⟩ := (hL z₀ c1 φ c2 c3 c4 a c5 s x0 h1 (cont_mono hφ le_rfl h2.le) ρ hρ.2 hρ.1).1 hρm
      obtain ⟨y, y1, y2⟩ := exists_between s2.2
      have e1 : -Side.right.sign * lam q - 2 * π * chi q * (n : ℝ) = -lam q - 2 * π * chi q * (n : ℝ) := by
        show -(1 : ℝ) * lam q - _ = _; ring
      have e2 := val_eq v3 v2 (hs ⟨y1, y2⟩) ⟨y1, y2⟩
      rw [e1] at e2
      exact ⟨n, fun r hr => e2 ▸ v3 r hr, v1⟩
  · rintro hr ⟨ρ, hρ, hρm⟩
    obtain ⟨φ', a', B⟩ := enter_bwd F hch hφ le_rfl h1 h2.le hr
    obtain ⟨τ, t1, t2⟩ := B.bwd F le_rfl h2.le hr
    have h0 := B.zero_left F h2 h1 le_rfl hx t1 t2
    have hin : ∀ r ∈ Ioo x0 t, r ∈ Ioo s t := fun r hr => ⟨h1.trans hr.1, hr.2⟩
    have hbk : ∀ r ∈ Ioo x0 t, _ := fun r hr => B.bank F (hin r hr) (hρ.2 r hr).1 (N78_Mva.on_line Subset.rfl hρ hr)
    obtain ⟨m1, ⟨n, m2⟩, m3⟩ := B.mono h1.le h2 le_rfl fun r hr => (hbk r hr).1
    have hlim : Tendsto (fun r : ℝ => (φ' (r : ℂ)).re) (𝓝[Ioo x0 t] x0) (𝓝 0) := by
      have := (Complex.continuous_re.tendsto _).comp (real_right B.cont h1 h2 le_rfl)
      rwa [h0] at this
    have hne : NeBot (𝓝[Ioo x0 t] x0) := left_nhdsWithin_Ioo_neBot h2
    have hpos : ∀ r ∈ Ioo x0 t, 0 < (φ' (r : ℂ)).re := fun r hr => by
      obtain ⟨r', r1, r2⟩ := exists_between hr.1
      have hr' : r' ∈ Ioo x0 t := ⟨r1, r2.trans hr.2⟩
      refine (le_of_tendsto hlim ?_).trans_lt (m1 hr' hr r2)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds r1)] with y y1 y2 using (m1 y1 hr' y2).le
    cases σ with
    | right =>
      obtain ⟨y, y1, y2⟩ := exists_between h2
      exact absurd (hbk y ⟨y1, y2⟩).2.2 (not_le.2 (by linarith [hpos y ⟨y1, y2⟩]))
    | left =>
      have hp : 0 < p - e .left := sub_pos.2 F.S.mid.1
      obtain ⟨t', s1, s2⟩ := ((hlim.eventually (Iio_mem_nhds hp)).and self_mem_nhdsWithin).exists
      have hs : Ioo x0 t' ⊆ Ioo x0 t := Ioo_subset_Ioo_right s2.2.le
      have hw : OnWall φ' a' x0 t' n := fun r hr => ⟨by rw [(hbk r (hs hr)).1, Complex.ofReal_im], m2 r (hs hr)⟩
      have v1 := B.val F ((F.wide.start φ' a' B.chart s x0 t' h1 s2.1 (cont_mono B.cont le_rfl s2.2.le) (zero_run F h0) n).2 (t1.bwd t2) hw)
      have v2 : HasVal q g φ a x0 t' (-Side.left.sign * lam q - 2 * π * chi q * (n : ℝ)) :=
        B.near_val F (fun r hr => m3 r (hs hr)) (fun r hr => m2 r (hs hr)) fun r hr => by
          rw [uIoo_of_gt hp]
          exact ⟨hpos r (hs hr), lt_trans (m1 (hs hr) s2 hr.2) s1⟩
      obtain ⟨k, v3⟩ := (hL z₀ c1 φ c2 c3 c4 a c5 x0 t h2 (cont_mono hφ h1.le le_rfl) ρ hρ.2 hρ.1).2 hρm
      obtain ⟨y, y1, y2⟩ := exists_between s2.1
      have e1 : -Side.left.sign * lam q - 2 * π * chi q * (n : ℝ) = lam q - 2 * π * chi q * (n : ℝ) := by
        show -(-1 : ℝ) * lam q - _ = _; ring
      have e2 := val_eq v3 v2 (hs ⟨y1, y2⟩) ⟨y1, y2⟩
      rw [e1] at e2
      exact ⟨n, v1, fun r hr => e2 ▸ v3 r hr⟩

/-- **All clauses of the continuation.** -/
theorem cont_sides (F : Fr q L z x p e σ c g g') {γ : Ray} (hγ : Ray.limitPath hWin z γ = L) (hL : SideValues q (TT L (e σ) c) g L 0)
    (hx : ∀ y, GapLands z γ y → y = x) : ContSides q z (TT L (e σ) c) g γ (c.map (Fy L (e σ))) := by
  refine ⟨side_values F, by rw [hγ]; exact join_seed F hL, fun y hy => ⟨start_tie F, fun y' _ => ⟨fun h => ?_, join_self F _⟩⟩⟩
  rw [hx y hy] at h
  exact land_tie F h

end IGBlueprint.Lib.N78_Mvc
