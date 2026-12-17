import IGBlueprint.Lib.N9_2Drift
import InteractingSLE.Spec.Ito.Observable

/-!
# Node 9.2: the observable `Q^a (1/4 + J^α)` and its Itô generator

IG.tex 3583-3639, in the half-plane clock `τ`. The state is a point `(Λ, y)` of
`(Fin 5 → ℝ) × ℝ` (Leo's `Ito.itoGen` setting): `y` is the Brownian coordinate and

* `Λ 0 = R - (W - √κ B)`, so that `U = R - W = Λ 0 - √κ y`;
* `Λ 1 = H = g_τ(1) - R`, `Λ 2 = S = U + V = R - L`, `Λ 3 = K = g_τ(2) - R`;
* `Λ 4 = log g_τ'(1)`, so that `Q = g_τ'(1)/H = e^{Λ 4}/H`.

All five coordinates have finite variation. With `c = B/(2α)` the quantity `J = Y + D` of IG.tex 3621
is `jF c b U H S K = H/(U+H) + c H/S + b H/(K-H)`, and the observable is
`obs = Q^a (1/4 + J^α)` (`phi`). Only `U` involves `y`, so `obs` is smooth on the open set
`region` (`H > 0`, `U + H > 0`, `S > 0`, `K > H`) even through `U = 0`.

`itoGen_obs_le`: at a point with `U, V > 0` and the drifts of the coordinates
(`dU = -√κ dB + ((2+q)/U - p/V)dτ`, `dH = (2/(U+H) - 2/U)dτ`, `dS = (2/U + 2/V)dτ`,
`dK = (2/(K+U) - 2/U)dτ`, `d log g'(1) = -2/(U+H)² dτ`), with `p ≤ B` and
`q ≥ r - CU/(K+U)`, Leo's generator `partialFst obs · v + ½ partialSndSnd obs` is
nonpositive. It is the `s`-clock bound `N9_2Drift.generator_le` divided by
`dτ/ds = U(U+H)/2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N9_2Obs

/-- `J = Y + D` in the coordinates `(U, H, S, K)`. -/
def jF (c b U H S K : ℝ) : ℝ := H / (U + H) + c * H / S + b * H / (K - H)

/-- The derivative of `jF` along a curve with velocities `u', h', s', k'`. -/
def jDer (c b U H S K u' h' s' k' : ℝ) : ℝ :=
  (h' * (U + H) - H * (u' + h')) / (U + H) ^ 2 + c * (h' * S - H * s') / S ^ 2 +
    b * (h' * (K - H) - H * (k' - h')) / (K - H) ^ 2

/-- `Q^a (1/4 + J^α)` with `Q = e^L / H`. -/
def phi (a α c b U H S K L : ℝ) : ℝ :=
  Real.exp (a * (L - Real.log H)) * (1 / 4 + jF c b U H S K ^ α)

theorem jF_pos {c b U H S K : ℝ} (hc0 : 0 ≤ c) (hb0 : 0 ≤ b) (hH : 0 < H) (h1 : 0 < U + H)
    (h2 : 0 < S) (h3 : H < K) : 0 < jF c b U H S K := by
  unfold jF
  have e1 := div_pos hH h1
  have e2 := div_nonneg (mul_nonneg hc0 hH.le) h2.le
  have e3 := div_nonneg (mul_nonneg hb0 hH.le) (sub_pos.2 h3).le
  linarith

theorem hasDerivAt_jF {c b : ℝ} {u h s k : ℝ → ℝ} {u' h' s' k' t U H S K : ℝ}
    (hu : HasDerivAt u u' t) (hh : HasDerivAt h h' t) (hs : HasDerivAt s s' t)
    (hk : HasDerivAt k k' t) (hu0 : u t = U) (hh0 : h t = H) (hs0 : s t = S) (hk0 : k t = K)
    (h1 : U + H ≠ 0) (h2 : S ≠ 0) (h3 : K - H ≠ 0) :
    HasDerivAt (fun t => jF c b (u t) (h t) (s t) (k t)) (jDer c b U H S K u' h' s' k') t := by
  subst hu0 hh0 hs0 hk0
  have e1 := hh.div (hu.add hh) h1
  have e2 := (hh.const_mul c).div hs h2
  have e3 := (hh.const_mul b).div (hk.sub hh) h3
  exact ((e1.add e2).add e3).congr_deriv (by
    simp only [Pi.add_apply, Pi.sub_apply]
    unfold jDer
    ring)

theorem hasDerivAt_phi {a α c b : ℝ} {u h s k l : ℝ → ℝ} {u' h' s' k' l' t U H S K L : ℝ}
    (hu : HasDerivAt u u' t) (hh : HasDerivAt h h' t) (hs : HasDerivAt s s' t)
    (hk : HasDerivAt k k' t) (hl : HasDerivAt l l' t) (hu0 : u t = U) (hh0 : h t = H)
    (hs0 : s t = S) (hk0 : k t = K) (hl0 : l t = L) (hH : 0 < H) (h1 : U + H ≠ 0) (h2 : S ≠ 0)
    (h3 : K - H ≠ 0) (hJ : jF c b U H S K ≠ 0) :
    HasDerivAt (fun t => phi a α c b (u t) (h t) (s t) (k t) (l t))
      (Real.exp (a * (L - Real.log H)) * (a * (l' - h' / H) * (1 / 4 + jF c b U H S K ^ α) +
        α * jF c b U H S K ^ (α - 1) * jDer c b U H S K u' h' s' k')) t := by
  have hj := hasDerivAt_jF (c := c) (b := b) hu hh hs hk hu0 hh0 hs0 hk0 h1 h2 h3
  subst hu0 hh0 hs0 hk0 hl0
  have hE := ((hl.sub (hh.log hH.ne')).const_mul a).exp
  have hP := (hj.rpow_const (p := α) (Or.inl hJ)).const_add (1 / 4)
  exact (hE.mul hP).congr_deriv (by
    simp only [Pi.sub_apply]
    ring)

/-- The state space of Leo's Itô formula. -/
abbrev Pt := (Fin 5 → ℝ) × ℝ

/-- The observable `Q^a (1/4 + J^α)` on the state space. -/
def obs (κ a α c b : ℝ) (z : Pt) : ℝ :=
  phi a α c b (z.1 0 - Real.sqrt κ * z.2) (z.1 1) (z.1 2) (z.1 3) (z.1 4)

/-- The open set where the observable is smooth. -/
def region (κ : ℝ) : Set Pt :=
  {z | 0 < z.1 1 ∧ 0 < z.1 0 - Real.sqrt κ * z.2 + z.1 1 ∧ 0 < z.1 2 ∧ z.1 1 < z.1 3}

theorem isOpen_region (κ : ℝ) : IsOpen (region κ) := by
  have hc : ∀ i : Fin 5, Continuous fun z : Pt => z.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  have hu : Continuous fun z : Pt => z.1 0 - Real.sqrt κ * z.2 + z.1 1 :=
    ((hc 0).sub (continuous_const.mul continuous_snd)).add (hc 1)
  exact (isOpen_lt continuous_const (hc 1)).inter ((isOpen_lt continuous_const hu).inter
    ((isOpen_lt continuous_const (hc 2)).inter (isOpen_lt (hc 1) (hc 3))))

theorem contDiffAt_obs {κ a α c b : ℝ} (hc0 : 0 ≤ c) (hb0 : 0 ≤ b) {z : Pt}
    (hz : z ∈ region κ) {n : WithTop ℕ∞} : ContDiffAt ℝ n (obs κ a α c b) z := by
  obtain ⟨hH, hUH, hS, hK⟩ := hz
  have hc : ∀ i : Fin 5, ContDiff ℝ n fun z : Pt => z.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hu : ContDiff ℝ n fun z : Pt => z.1 0 - Real.sqrt κ * z.2 :=
    (hc 0).sub (contDiff_const.mul contDiff_snd)
  have hJ : ContDiffAt ℝ n (fun z : Pt => z.1 1 / (z.1 0 - Real.sqrt κ * z.2 + z.1 1) +
      c * z.1 1 / z.1 2 + b * z.1 1 / (z.1 3 - z.1 1)) z :=
    (((hc 1).contDiffAt.div (hu.add (hc 1)).contDiffAt hUH.ne').add
      ((contDiffAt_const.mul (hc 1).contDiffAt).div (hc 2).contDiffAt hS.ne')).add
      ((contDiffAt_const.mul (hc 1).contDiffAt).div ((hc 3).sub (hc 1)).contDiffAt
        (sub_pos.2 hK).ne')
  have hJ0 := jF_pos (U := z.1 0 - Real.sqrt κ * z.2) hc0 hb0 hH hUH hS hK
  show ContDiffAt ℝ n (fun z : Pt => Real.exp (a * (z.1 4 - Real.log (z.1 1))) *
    (1 / 4 + (z.1 1 / (z.1 0 - Real.sqrt κ * z.2 + z.1 1) +
      c * z.1 1 / z.1 2 + b * z.1 1 / (z.1 3 - z.1 1)) ^ α)) z
  exact (contDiffAt_const.mul ((hc 4).contDiffAt.sub ((hc 1).contDiffAt.log hH.ne'))).exp.mul
    (contDiffAt_const.add (hJ.rpow_const_of_ne hJ0.ne'))

theorem contDiffOn_obs {κ a α c b : ℝ} (hc0 : 0 ≤ c) (hb0 : 0 ≤ b) :
    ContDiffOn ℝ 3 (obs κ a α c b) (region κ) := fun _ hz =>
  (contDiffAt_obs hc0 hb0 hz).contDiffWithinAt

/-- The first derivative in the Brownian coordinate. -/
theorem partialSnd_obs {κ a α c b : ℝ} (hc0 : 0 ≤ c) (hb0 : 0 ≤ b) {w : Pt}
    (hw : w ∈ region κ) :
    InteractingSLE.Ito.partialSnd (obs κ a α c b) w =
      Real.exp (a * (w.1 4 - Real.log (w.1 1))) *
        (α * jF c b (w.1 0 - Real.sqrt κ * w.2) (w.1 1) (w.1 2) (w.1 3) ^ (α - 1) *
          (Real.sqrt κ * w.1 1 / (w.1 0 - Real.sqrt κ * w.2 + w.1 1) ^ 2)) := by
  have hdiff := (contDiffAt_obs (a := a) (α := α) hc0 hb0 hw (n := 1)).differentiableAt
    one_ne_zero
  obtain ⟨hH, hUH, hS, hK⟩ := hw
  refine InteractingSLE.Ito.partialSnd_eq_of_hasDerivAt hdiff ?_
  have hu : HasDerivAt (fun y : ℝ => w.1 0 - Real.sqrt κ * y) (-Real.sqrt κ) w.2 := by
    have := ((hasDerivAt_id' w.2).const_mul (Real.sqrt κ)).const_sub (w.1 0)
    rwa [mul_one] at this
  have h := hasDerivAt_phi (a := a) (α := α) (c := c) (b := b)
    (U := w.1 0 - Real.sqrt κ * w.2) (H := w.1 1) (S := w.1 2) (K := w.1 3) (L := w.1 4) hu
    (hasDerivAt_const w.2 (w.1 1)) (hasDerivAt_const w.2 (w.1 2))
    (hasDerivAt_const w.2 (w.1 3)) (hasDerivAt_const w.2 (w.1 4)) rfl rfl rfl rfl rfl hH
    hUH.ne' hS.ne' (sub_pos.2 hK).ne' (jF_pos hc0 hb0 hH hUH hS hK).ne'
  exact h.congr_deriv (by unfold jDer; ring)

/-- The second derivative in the Brownian coordinate. -/
theorem partialSndSnd_obs {κ a α c b : ℝ} (hc0 : 0 ≤ c) (hb0 : 0 ≤ b) {z : Pt}
    (hz : z ∈ region κ) :
    InteractingSLE.Ito.partialSndSnd (obs κ a α c b) z =
      Real.exp (a * (z.1 4 - Real.log (z.1 1))) * α * (Real.sqrt κ * Real.sqrt κ) * z.1 1 *
        ((α - 1) * jF c b (z.1 0 - Real.sqrt κ * z.2) (z.1 1) (z.1 2) (z.1 3) ^ (α - 2) *
            z.1 1 / (z.1 0 - Real.sqrt κ * z.2 + z.1 1) ^ 4 +
          2 * jF c b (z.1 0 - Real.sqrt κ * z.2) (z.1 1) (z.1 2) (z.1 3) ^ (α - 1) /
            (z.1 0 - Real.sqrt κ * z.2 + z.1 1) ^ 3) := by
  have hcd := contDiffAt_obs (a := a) (α := α) hc0 hb0 hz (n := 2)
  have hopen : ∀ᶠ y in 𝓝 z.2, ((z.1, y) : Pt) ∈ region κ := by
    have hc : Continuous fun y : ℝ => ((z.1, y) : Pt) := continuous_const.prodMk continuous_id
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_region κ).mem_nhds hz)
  obtain ⟨hH, hUH, hS, hK⟩ := hz
  refine InteractingSLE.Ito.partialSndSnd_eq_of_hasDerivAt hcd
    (g := fun y => Real.exp (a * (z.1 4 - Real.log (z.1 1))) *
      (α * jF c b (z.1 0 - Real.sqrt κ * y) (z.1 1) (z.1 2) (z.1 3) ^ (α - 1) *
        (Real.sqrt κ * z.1 1 / (z.1 0 - Real.sqrt κ * y + z.1 1) ^ 2)))
    (hopen.mono fun y hy => partialSnd_obs hc0 hb0 hy) ?_
  have hu : HasDerivAt (fun y : ℝ => z.1 0 - Real.sqrt κ * y) (-Real.sqrt κ) z.2 := by
    have := ((hasDerivAt_id' z.2).const_mul (Real.sqrt κ)).const_sub (z.1 0)
    rwa [mul_one] at this
  have hJ0 := jF_pos hc0 hb0 hH hUH hS hK
  have hj := hasDerivAt_jF (c := c) (b := b) (U := z.1 0 - Real.sqrt κ * z.2) (H := z.1 1)
    (S := z.1 2) (K := z.1 3) hu (hasDerivAt_const z.2 (z.1 1)) (hasDerivAt_const z.2 (z.1 2))
    (hasDerivAt_const z.2 (z.1 3)) rfl rfl rfl rfl hUH.ne' hS.ne' (sub_pos.2 hK).ne'
  have hP := (hj.rpow_const (p := α - 1) (Or.inl hJ0.ne')).const_mul α
  have hd : HasDerivAt (fun y : ℝ => (z.1 0 - Real.sqrt κ * y + z.1 1) ^ 2)
      (2 * (z.1 0 - Real.sqrt κ * z.2 + z.1 1) * (-Real.sqrt κ)) z.2 :=
    ((hu.add_const (z.1 1)).pow 2).congr_deriv (by norm_num)
  have hq := (hasDerivAt_const z.2 (Real.sqrt κ * z.1 1)).div hd (pow_ne_zero 2 hUH.ne')
  have e := (hP.mul hq).const_mul (Real.exp (a * (z.1 4 - Real.log (z.1 1))))
  refine e.congr_deriv ?_
  have e2 : α - 1 - 1 = α - 2 := by ring
  have hUH' := hUH.ne'
  have hS' := hS.ne'
  have hK' := (sub_pos.2 hK).ne'
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [e2]
  unfold jDer
  field_simp
  ring

/-- **The Itô generator of `Q^a (1/4 + J^α)` is nonpositive** (IG.tex 3583-3639, in the clock
`τ`). -/
theorem itoGen_obs_le {κ a α c b r C B q p U V H K : ℝ} {z : Pt} {v : Fin 5 → ℝ}
    (hκ : 0 < κ) (hκ4 : κ ≤ 4) (hU : 0 < U) (hV : 0 < V) (hH : 0 < H) (hKH : H < K)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hp : p ≤ B) (hq : r - C * U / (K + U) ≤ q)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hαd : α ≤ 4 / κ * ((2 + r) / 2) / 2)
    (hb : b = 0 ∨ 1 ≤ b) (hCb : C ≤ 2 * α * b) (hc : c = B / (2 * α))
    (hz0 : z.1 0 - Real.sqrt κ * z.2 = U) (hz1 : z.1 1 = H) (hz2 : z.1 2 = U + V)
    (hz3 : z.1 3 = K)
    (hv0 : v 0 = (2 + q) / U - p / V) (hv1 : v 1 = 2 / (U + H) - 2 / U)
    (hv2 : v 2 = 2 / U + 2 / V) (hv3 : v 3 = 2 / (K + U) - 2 / U)
    (hv4 : v 4 = -2 / (U + H) ^ 2)
    (ha : a * (jF c b U H (U + V) K ^ (1 - α) / 4 + jF c b U H (U + V) K) ≤
      α * ((2 + r) / 2) / 2) :
    InteractingSLE.Ito.itoGen (obs κ a α c b) z v ≤ 0 := by
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hb0 : 0 ≤ b := by rcases hb with h | h <;> linarith
  have hUH : 0 < U + H := add_pos hU hH
  have hUV : 0 < U + V := add_pos hU hV
  have hKH' : 0 < K - H := sub_pos.2 hKH
  have hKU : 0 < K + U := by linarith
  have hz : z ∈ region κ := ⟨by rw [hz1]; exact hH, by rw [hz0, hz1]; exact hUH,
    by rw [hz2]; exact hUV, by rw [hz1, hz3]; exact hKH⟩
  have hJ0 := jF_pos hc0 hb0 hH hUH hUV hKH
  -- the derivative along the coordinates
  have hl : ∀ i : Fin 5, HasDerivAt (fun t : ℝ => (z.1 + t • v) i) (v i) 0 := fun i => by
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (z.1 i)
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp
  have hFst : InteractingSLE.Ito.partialFst (obs κ a α c b) z v =
      Real.exp (a * (z.1 4 - Real.log H)) *
        (a * (v 4 - v 1 / H) * (1 / 4 + jF c b U H (U + V) K ^ α) +
          α * jF c b U H (U + V) K ^ (α - 1) *
            jDer c b U H (U + V) K (v 0) (v 1) (v 2) (v 3)) := by
    refine InteractingSLE.Ito.partialFst_eq_of_hasDerivAt
      ((contDiffAt_obs (a := a) (α := α) hc0 hb0 hz (n := 1)).differentiableAt one_ne_zero) ?_
    exact hasDerivAt_phi (a := a) (α := α) (c := c) (b := b) (U := U) (H := H) (S := U + V)
      (K := K) (L := z.1 4) ((hl 0).sub_const (Real.sqrt κ * z.2)) (hl 1) (hl 2) (hl 3) (hl 4)
      (by simpa using hz0) (by simpa using hz1) (by simpa using hz2) (by simpa using hz3)
      (by simp) hH hUH.ne' hUV.ne' hKH'.ne' hJ0.ne'
  have hSnd := partialSndSnd_obs (a := a) (α := α) hc0 hb0 hz
  rw [hz0, hz1, hz2, hz3, Real.mul_self_sqrt hκ.le] at hSnd
  show InteractingSLE.Ito.partialFst (obs κ a α c b) z v +
    1 / 2 * InteractingSLE.Ito.partialSndSnd (obs κ a α c b) z ≤ 0
  rw [hFst, hSnd]
  set J := jF c b U H (U + V) K with hJdef
  set E := Real.exp (a * (z.1 4 - Real.log H)) with hEdef
  have hE : 0 < E := Real.exp_pos _
  -- the quantities of the `s` clock
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = H / (U + H) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = U / H := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (U + V) / H := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = K / H := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = A * (A + 1) / (A - Z) := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : ℝ, N' = N * (N - 1) * Y / (1 + (N - 1) * Y) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B / (2 * α * A) + b / (N - 1) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = -(B / (2 * α) * (A' / A ^ 2)) - b * (N' / (N - 1) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = U * (U + H) / 2 * (-(H / (U + H) ^ 2) * ((2 + q) / U - p / V) +
      U / (U + H) ^ 2 * (2 / (U + H) - 2 / U) + κ / 2 * (2 * H / (U + H) ^ 3)) := ⟨_, rfl⟩
  obtain ⟨σ2, hσ⟩ : ∃ σ2 : ℝ, σ2 = U * (U + H) / 2 * (κ * (H / (U + H) ^ 2) ^ 2) := ⟨_, rfl⟩
  have hU' := hU.ne'
  have hV' := hV.ne'
  have hH' := hH.ne'
  have hα' := hα0.ne'
  have hUH0 := hUH.ne'
  have hUV0 := hUV.ne'
  have hKH0 := hKH'.ne'
  have hKU0 := hKU.ne'
  have hJYD : J = Y + D := by
    rw [hJdef, hY, hD, hA, hN, hc, div_sub_one hH']
    unfold jF
    field_simp
    ring
  have hgen := N9_2Drift.generator_le hκ hκ4 hU hV hH hKH hB hC hp hq hα0 hα1 hαd hb hCb hY hZ
    hA hN hA' hN' hD hD' hμ hσ (by rw [← hJYD]; exact ha)
  rw [← hJYD] at hgen
  -- the clock change `dτ/ds = U(U+H)/2`
  have i1 : U * (U + H) / 2 * (v 4 - v 1 / H) = Y := by
    rw [hv1, hv4, hY]
    field_simp
    ring
  have hA2 : A' / A ^ 2 = H * (U + V + H) / ((U + V) * V) := by
    have hAZ : (U + V) / H - U / H = V / H := by ring
    rw [hA', hZ, hA, hAZ]
    field_simp
  have hN2 : N' / (N - 1) ^ 2 = K * H / ((K - H) * (U + K)) := by
    have e1 : K / H - 1 = (K - H) / H := div_sub_one hH'
    have hUK : U + K ≠ 0 := by linarith
    have e2 : 1 + (K - H) / H * (H / (U + H)) = (U + K) / (U + H) := by
      field_simp
      ring
    rw [hN', hN, hY, e1, e2]
    field_simp
  have i2 : U * (U + H) / 2 * jDer c b U H (U + V) K (v 0) (v 1) (v 2) (v 3) +
      U * (U + H) / 2 * κ * H / (U + H) ^ 3 = μ + D' := by
    have hUK : U + K ≠ 0 := by linarith
    rw [hμ, hD', hA2, hN2]
    unfold jDer
    rw [hv0, hv1, hv2, hv3, hc]
    field_simp
    ring
  have i3 : J ^ (α - 1) = J ^ (α - 2) * J := by
    rw [← Real.rpow_add_one hJ0.ne']
    congr 1
    ring
  have i4 : α * J ^ (α - 1) * ((α - 1) * σ2 / (2 * J)) = α * (α - 1) * J ^ (α - 2) * σ2 / 2 := by
    rw [i3]
    have := hJ0.ne'
    field_simp
  have key : U * (U + H) / 2 *
      (E * (a * (v 4 - v 1 / H) * (1 / 4 + J ^ α) +
          α * J ^ (α - 1) * jDer c b U H (U + V) K (v 0) (v 1) (v 2) (v 3)) +
        1 / 2 * (E * α * κ * H * ((α - 1) * J ^ (α - 2) * H / (U + H) ^ 4 +
          2 * J ^ (α - 1) / (U + H) ^ 3))) =
      E * (a * Y * (1 / 4 + J ^ α) +
        α * J ^ (α - 1) * (μ + D' + (α - 1) * σ2 / (2 * J))) := by
    generalize hG : U + H = G at i1 i2 hσ ⊢
    linear_combination (E * a * (1 / 4 + J ^ α)) * i1 + (E * α * J ^ (α - 1)) * i2 - E * i4 -
      (E * α * (α - 1) * J ^ (α - 2) / 2) * hσ
  have hT : 0 < U * (U + H) / 2 := by positivity
  have hprod := mul_nonpos_of_nonneg_of_nonpos hE.le hgen
  rw [← key] at hprod
  by_contra hcon
  push Not at hcon
  have := mul_pos hT hcon
  linarith

end IGBlueprint.Lib.N9_2Obs
