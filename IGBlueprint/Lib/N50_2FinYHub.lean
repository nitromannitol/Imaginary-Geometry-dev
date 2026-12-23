import IGBlueprint.Lib.N50_2FinYSwg
import IGBlueprint.Lib.N50_2FinYPin
import IGBlueprint.Lib.N50_2FinZGen
import IGBlueprint.Lib.N50_2FinYDet

/-!
# Node 50.2, step `LowStep`: one index shift for all lower disks of a new point

`Hub.two`: two lenses of the new point `p` are seen from one close mark. `hub_common`: if the field of each lower disk of a mark has the property `Pn`, then the
index shift which gives `Pn` for the field of a lower disk of `p` is the same for all of these disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N50_2Fin.LastZ
open IGBlueprint.Lib.N29_11Fin (line Alt)
open IGBlueprint.Lib.N34_5Fin (wls Geo)
open IGBlueprint.Lib.N36_2Fin (arl)

variable {k K : ℝ} {p : ℂ} {S : Set ℂ} {e e' : ℂ → PlaneRay} {x y : PlaneRay} {c : Contour} {T : ℂ → ℝ} {𝒱 : Ultrafilter ℂ} {D : ℤ}

theorem hub_two (H₀ : Hub k e e' S c T p x y D 𝒱) {l₁ l₂ : Lens} (h₁ : l₁.atWalls k (wl x y D) .left) (h₂ : l₂.atWalls k (wl x y D) .left) :
    ∃ w ∈ S, ∃ d', Alt (e w) (e' w) d' ∧ ∃ N : ℤ, ∀ l : Lens, l = l₁ ∨ l = l₂ → ∃ l' : Lens, l'.atWalls k (wl (e w) (e' w) d') .left ∧ l'.scaled ∧
      ∃ r : ℝ, 0 < r ∧ ∀ ζ ∈ H, l'.project ζ + w = l.project (r * ζ) + p ∧ arl l' ζ = arl l (r * ζ) + N * (2 * π) := by
  have key : ∀ {l : Lens}, l.atWalls k (wl x y D) .left → ∃ ε > 0, ∀ a ∈ closure (points l.dom), ε ≤ Real.exp a.re := fun {l} hl => by
    obtain ⟨-, -, d3, -⟩ := H₀.disk hl
    obtain ⟨ε, hε, h1, -⟩ := H₀.M.near H₀.F.area.1 H₀.P.once H₀.P.val d3
    refine ⟨ε, hε, fun a ha => ?_⟩
    have h5 : Complex.exp a + p ∈ closure (points (l.window p)) := by
      have h8 : IsClosed ((fun a => Complex.exp a + p) ⁻¹' closure (points (l.window p))) := isClosed_closure.preimage (expc p)
      have h9 : points l.dom ⊆ (fun a => Complex.exp a + p) ⁻¹' closure (points (l.window p)) := fun b hb =>
        subset_closure (s := points (l.window p)) (by rw [win_eq]; exact mem_image_of_mem (fun a => Complex.exp a + p) hb)
      exact closure_minimal h9 h8 ha
    have := h1 _ h5
    rwa [dist_eq_norm, add_sub_cancel_right, Complex.norm_exp] at this
  obtain ⟨ε₁, p1, g1⟩ := key h₁
  obtain ⟨ε₂, p2, g2⟩ := key h₂
  set ε := min ε₁ ε₂ with hε
  have p0 : 0 < ε := lt_min p1 p2
  have h4 : ∀ᶠ w in (𝒱 : Filter ℂ), w ∈ ball p (ε / 4) := H₀.lim (ball_mem_nhds p (by positivity))
  obtain ⟨w, ⟨⟨d', a1, a2, -⟩, hw⟩, hS⟩ := (((H₀.rys (Real.log ε - 1 / 2)).and h4).and H₀.mem).exists
  obtain ⟨N, hN⟩ := a2.swing_arl (k := k)
  refine ⟨w, hS, d', a1, N, fun l hl => ?_⟩
  have hlw : l.atWalls k (wl x y D) .left ∧ ∀ a ∈ closure (points l.dom), ε ≤ Real.exp a.re := by
    rcases hl with rfl | rfl
    · exact ⟨h₁, fun a ha => (min_le_left _ _).trans (g1 a ha)⟩
    · exact ⟨h₂, fun a ha => (min_le_right _ _).trans (g2 a ha)⟩
  obtain ⟨l', q1, q2, -, q3⟩ := hN p w l (by ring) hlw.1 (H₀.disk hlw.1).1 (fun a ha => by
    have hd : ‖p - w‖ < ε / 4 := by rw [← dist_eq_norm, dist_comm]; exact hw
    show 4 * ‖p - w‖ < _
    linarith [hlw.2 a ha]) fun a ha => by
      rw [sub_add_cancel]; exact (Real.log_le_iff_le_exp p0).2 (hlw.2 a ha)
  exact ⟨l', q1, q2, q3⟩

/-- **The lower field from two points**, with the difference of the arguments. -/
theorem low_two (hk : 0 < k) {l l' : Lens} {z z' : ℂ} (v : l.valid) (v' : l'.valid) (i : InjOn l.project H) (i' : InjOn l'.project H) {r : ℝ} (hr : 0 < r)
    {N : ℤ} (h : ∀ ζ ∈ H, l'.project ζ + z' = l.project (r * ζ) + z ∧ arl l' ζ = arl l (r * ζ) + N * (2 * π)) (g : PlaneField) :
    l'.lowerField k z' g = shift (scaleField r⁻¹ (l.lowerField k z g)) (N * period k) := by
  have hF : DifferentiableOn ℂ (N36_2Fin.prj l z) H := (N36_2Fin.prj_diff v).add_const z
  have hj : InjOn (N36_2Fin.prj l z) H := fun x hx y hy h => i hx hy (add_right_cancel h)
  have hc : ContinuousOn (fun x => -chi k * arl l x) H := continuousOn_const.mul (N36_2Fin.arl_spec v z).1
  obtain ⟨k1, k2⟩ := N36_2Fin.Scl.bij_scale hr
  have hF' : DifferentiableOn ℂ (N36_2Fin.prj l' z') H := (N36_2Fin.prj_diff v').add_const z'
  have hj' : InjOn (N36_2Fin.prj l' z') H := fun x hx y hy h => i' hx hy (add_right_cancel h)
  have hc' : ContinuousOn (fun x => -chi k * arl l' x) H := continuousOn_const.mul (N36_2Fin.arl_spec v' z').1
  have key : l'.unsigned k z' g = shift (scaleField r (l.unsigned k z g)) (-N * period k) := by
    rw [N36_2Fin.uns_eq hk v i, N36_2Fin.uns_eq hk v' i']
    have e1 : scaleField r (pullAdd hWin (N36_2Fin.prj l z) (fun x => -chi k * arl l x) g) =
        pullAdd hWin (fun ζ => N36_2Fin.prj l z (r * ζ)) (fun ζ => -chi k * arl l (r * ζ)) g := by
      refine (N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) (b := (0 : ℂ → ℝ)) hF hj (fun _ _ => mem_univ _) hc k1 k2.injOn k2.mapsTo
        continuousOn_const g).trans ?_
      congr 1; funext ζ; simp
    rw [e1]
    refine ((sh_pull (U := ⊤) (V := hWin) (hF.comp k1 k2.mapsTo) (hj.comp k2.injOn k2.mapsTo) (fun _ _ => mem_univ _) (hc.comp k1.continuousOn k2.mapsTo)
      (-N * period k) g).trans ?_).symm
    refine N14_1.pullAdd_congrOn (V := hWin) (fun ζ hζ => ((h ζ hζ).1).symm) (fun ζ hζ => ?_) g
    show -chi k * arl l (r * ζ) + -N * period k = -chi k * arl l' ζ
    rw [(h ζ hζ).2]; unfold period; ring
  show signedIn k (shift (l'.unsigned k z' g) _) = shift (scaleField r⁻¹ (signedIn k (shift (l.unsigned k z g) _))) _
  rw [key, N25_2Pin.shift_shift, add_comm, ← N25_2Pin.shift_shift, in_shift, ← scale_shift hr, in_scale k hr]
  congr 1; ring

/-- A lens on a side of the new point. -/
theorem hub_len {q : ℕ → ℂ} (H₀ : Hub k e e' (range q) c c.through p x y D 𝒱) {l : Lens} {s : Side} (h : l.atWalls k (wl x y D) s) :
    Len c p k (wl x y D) s l :=
  ⟨H₀.F.area, (thr H₀.F' (mem_insert p _)).2, H₀.onDisks s, side_eq H₀.W' (H₀.hD.trans (subset_insert _ _)) H₀.F' (mem_insert p _) s, h⟩

/-- A lens on a side of a mark. -/
theorem geo_len {q : ℕ → ℂ} {L R : ℕ → Ray} (G : Geo k q L R c) (h2 : 2 < k) (hD : dyadicSeeds ⊤ ⊆ range q) {i : ℕ} {l : Lens} {s : Side}
    (h : l.atWalls k (wls (L i) (R i)) s) : Len c (q i) k (wls (L i) (R i)) s l := by
  obtain ⟨E, E', W, F, -, -⟩ := G.world
  exact ⟨F.area, (thr F (mem_range_self i)).2, G.many h2 i s, side_eq W hD F (mem_range_self i) s, h⟩

/-- **One index shift for all lower disks of a new point.** -/
theorem hub_common {q : ℕ → ℂ} {L R : ℕ → Ray} (hk' : flowing k) (h2 : 2 < k) (H₀ : Hub k e e' (range q) c c.through p x y D 𝒱) (G : Gen k q L R c e e')
    {h : PlaneField} {g : ℕ → ℤ}
    (hT : ∀ j (l : Lens), l.atWalls k (wls (L j) (R j)) .left → l.scaled → Pn K (l.lowerField k (q j) (shift h (g j * period k))))
    {l₁ l₂ : Lens} (h₁ : l₁.atWalls k (wl x y D) .left) (h₂ : l₂.atWalls k (wl x y D) .left) {m₁ m₂ : ℤ}
    (P₁ : Pn K (l₁.lowerField k p (shift h (m₁ * period k)))) (P₂ : Pn K (l₂.lowerField k p (shift h (m₂ * period k)))) : m₁ = m₂ := by
  have hk := hk'.1
  obtain ⟨_, ⟨j, rfl⟩, d', hA, N, hN⟩ := hub_two H₀ h₁ h₂
  obtain ⟨n, hn⟩ := G.idL j
  obtain ⟨n', hn'⟩ := G.idR j
  have hw := wls_wl H₀.W H₀.hD H₀.F hn hn' (G.geo.many h2 j .right) hA
  have hP : period k ≠ 0 := (mul_pos (mul_pos two_pos Real.pi_pos) (chi_pos' hk')).ne'
  have key : ∀ l : Lens, l = l₁ ∨ l = l₂ → l.atWalls k (wl x y D) .left → ∀ m : ℤ, Pn K (l.lowerField k p (shift h (m * period k))) → m = g j - N :=
    fun l hl hlw m hP₀ => by
      obtain ⟨l', q1, q2, r, hr, q3⟩ := hN l hl
      rw [← hw] at q1
      have v := hlw.1.1
      have v' := q1.1.1
      have i := inj_lens (hub_len H₀ hlw)
      have i' := inj_lens (geo_len G.geo h2 H₀.hD q1)
      have h3 := low_two hk v v' i i' hr q3 (shift h (m * period k))
      have h4 := hT j l' q1 q2
      have h5 : shift h (g j * period k) = shift (shift h (m * period k)) ((g j - m : ℤ) * period k) := by
        rw [N25_2Pin.shift_shift]; congr 1; push_cast; ring
      rw [h5, low_shift hk v' i', h3, N25_2Pin.shift_shift] at h4
      have h6 := (hP₀.scale (inv_pos.2 hr)).shift h4
      have h7 : ((N - (g j - m) : ℤ) : ℝ) * period k = 0 := by push_cast; push_cast at h6; linarith
      have h8 : N - (g j - m) = 0 := by exact_mod_cast (mul_eq_zero.1 h7).resolve_right hP
      omega
  rw [key l₁ (.inl rfl) h₁ m₁ P₁, key l₂ (.inr rfl) h₂ m₂ P₂]

end IGBlueprint.Lib.N50_2Fin.LowY
