import IGBlueprint.Lib.N50_2FinZAsm

/-!
# Node 50.2, step `LastStep`: the contour visits the place of the target once

`wo_geo`: the order of the walls at a mark. `once_plane`: the contour visits the place of the target once. `OnceStep` (no probability): a point which
the contour visits once can be added to the marks. `markStep_of`: then the marks at the place of the target exist.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin (dense_dy)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw Fit fld trv J Once)
open IGBlueprint.Lib.N48_1Fin (Ord)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)

variable {K : ℝ} {u p : ℂ} {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {d : Host} {a b : ℕ}

/-- **The order of the walls at each mark.** -/
theorem wo_geo (h2 : 2 < k) (G : Geo k q L R c) (hD : dyadicSeeds ⊤ ⊆ range q) (i : ℕ) : Wo k (wls (L i) (R i)) := by
  obtain ⟨E, E', W, F, hE, hE'⟩ := G.world
  obtain ⟨n, hn⟩ := hE i
  obtain ⟨m, hm⟩ := hE' i
  have hi := mem_range_self (f := q) i
  have nE := W.nL _ hi
  have nE' := W.nR _ hi
  obtain ⟨D, hA⟩ := W.alt _ hi
  have e1 : wls (L i) (R i) = ((E (q i)).sequence, ((E' (q i)).addIndex (m - n)).sequence) := by rw [hn, hm, N34_5Fin.wls_eq nE]
  have e2 : (incidentPair k (wls (L i) (R i)) .right).1.gapRegion (incidentPair k (wls (L i) (R i)) .right).2 = N34_5Fin.Gp E E' (q i) (m - n) := by
    rw [e1]; exact N34_5Fin.gap_eq nE nE' _
  have B := (G.many h2 i .right).1
  rw [e2] at B
  have hV : (points (c.openSide (q i) .right)).Nonempty := by
    rw [(N32_3Fin.sideStep k E E' _ W hD c _ F _ hi D hA).2.1]
    obtain ⟨x, hx⟩ := N34_5Fin.bd_ne W hi hA (-D + 1)
    refine ⟨_, mem_image_of_mem _ (show x ∈ upSet (line (E' (q i)) (0 + 1 - D)) ∩ downSet (line (E (q i)) (0 + 1)) from ?_)⟩
    unfold N34_5Fin.Bd at hx
    rwa [show (0:ℤ) + 1 - D = -D + 1 by ring, show (0:ℤ) + 1 = -D + 1 + D by ring]
  have hg : (N34_5Fin.Gp E E' (q i) (m - n)).Nonempty := by
    obtain ⟨x, hx⟩ := hV
    obtain ⟨y, hy, -⟩ := B.surjOn hx
    exact ⟨y, hy⟩
  have hn : m - n = -D := N34_5Fin.pin_inj W hi hA hg fun x hx y hy h => B.injOn hx hy (by
    show Complex.exp x + q i = Complex.exp y + q i
    rw [h])
  obtain ⟨h3, h4⟩ := hA (m - n)
  rw [show m - n + D = 0 by omega] at h3 h4
  rw [e1]
  have key : ∀ {f g : ℝ → ℂ}, ProperLine f → ProperLine g → downSet f ⊆ downSet g → Below f g := fun {f g} hf hg h =>
    N29_5Fin.below_of_down hf hg fun _ ⟨t, e⟩ => closure_mono h ((N29_5Fin.mem_closure_downSet hf).2 (e ▸ (N29_5Fin.range_notMem_sides hf t).1))
  exact wo_of nE nE' ⟨key (properLine nE' _) (properLine nE _) h3, key (properLine nE _) (properLine nE' _) h4⟩

/-- **The contour visits the place of the target once.** -/
theorem once_plane (M : Mk d q L R a b) (h2K : 2 < d.k) (hc : d.clean) (hu : u ∈ H) (ho : Once (upF d) u) {s t : ℝ}
    (hs : d.c.η s = plc d u) (ht : d.c.η t = plc d u) : s = t := by
  obtain ⟨p1, p2⟩ := plc_mem hc hu
  obtain ⟨g, N⟩ : ∃ g, N36_2Fin.Lnk (upF d) d.inC (N36_2Fin.fw d.c d.z) (N36_2Fin.vis d.C d.z) g := by
    have := N36_2Fin.link M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)
    rw [M.z] at this; exact this
  have h1 : plc d u ∈ points (d.c.openSide d.z .right) := SphereTopology.isComp_subset ((M.right h2K).2.2 _ hc.2.1).2.2.1 p2
  have h2 := M.geo.future M.sites a
  rw [M.z] at h2
  rw [h2] at h1
  have hh : pt u ∈ half := ⟨u, hu, rfl⟩
  have key : ∀ r, d.c.η r = plc d u → ∃ x : unitInterval, (x : ℝ) ∈ (upF d).times (pt u) ∧
      ((g x : unitInterval) : ℝ) < 1 ∧ d.c.through d.z + (g x : ℝ) / (1 - (g x : ℝ)) = r := fun r hr => by
    have h3 : d.c.through d.z < r := not_le.1 fun h => h1 ⟨r, h, hr⟩
    set w := r - d.c.through d.z with hw
    have hw0 : 0 < w := sub_pos.2 h3
    have h4 : w / (1 + w) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    let y : unitInterval := ⟨w / (1 + w), by positivity, h4.le⟩
    have h5 : w / (1 + w) / (1 - w / (1 + w)) = w := by field_simp; ring
    have h6 : N36_2Fin.fw d.c d.z y = pt (plc d u) := by
      show (if w / (1 + w) < 1 then _ else _) = _
      rw [ite_eq_left h4, h5, hw, add_sub_cancel, hr]
    obtain ⟨x, hx⟩ := N.ran y (h6 ▸ mem_image_of_mem _ p2)
    have h7 : (upF d).run x = pt u := (N.run_iff hh x).2 (by rw [hx, h6, p1])
    exact ⟨x, ⟨x.2, h7⟩, by rw [hx]; exact h4, by rw [hx]; show _ + w / (1 + w) / (1 - w / (1 + w)) = r; rw [h5, hw, add_sub_cancel]⟩
  obtain ⟨x, x1, -, x4⟩ := key s hs
  obtain ⟨y, y1, -, y4⟩ := key t ht
  have e : x = y := Subtype.ext (ho.unique x1 y1)
  rw [← x4, ← y4, e]

/-- **A point which the contour visits once can be added to the marks.** No probability. -/
def OnceStep : Prop := ∀ (k : ℝ) (q : ℕ → ℂ) (L R : ℕ → Ray) (c : Contour) (p : ℂ), flowing k → 2 < k → Sites q (q 0) → Geo k q L R c →
  p ∉ range q → (∀ s t, c.η s = p → c.η t = p → s = t) → ∃ A B : Ray, ∃ q' L' R' b, Sites q' p ∧ Geo k q' L' R' c ∧
    (∀ i, ∃ m, q' m = q i ∧ L' m = L i ∧ R' m = R i) ∧ q' b = p ∧ L' b = A ∧ R' b = B

/-- A dense list of the half-plane through a given point. -/
theorem exists_inHalf_mem (hu : u ∈ H) : ∃ z, inHalf z ∧ ∃ i, z i = u := by
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := N48_1Fin.exists_inHalf
  by_cases h : u ∈ range z
  · exact ⟨z, ⟨⟨h1, h2⟩, h3⟩, h⟩
  refine ⟨fun n => n.casesOn u z, ⟨⟨?_, h2.trans (closure_mono ?_)⟩, ?_⟩, 0, rfl⟩
  · rintro _ ⟨n, rfl⟩
    cases n
    · exact hu
    · exact h1 (mem_range_self _)
  · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
  · intro m n e
    cases m <;> cases n
    · rfl
    · exact absurd ⟨_, e.symm⟩ h
    · exact absurd ⟨_, e⟩ h
    · exact congrArg _ (h3 e)

/-- **The marks at the place of the target.** -/
theorem markStep_of (hO : OnceStep) : MarkStep := by
  intro I K hK u hu z L R hR
  have hk := flw hK.1
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  have h2K := N48_1Fin.dual_wide hK
  have ho : ∀ᵐ g ∂J K, Once (plainFill K g) u := by
    obtain ⟨z, hz, i, hi⟩ := exists_inHalf_mem hu
    filter_upwards [hF.dense z hz] with g h1
    rw [← hi]; exact h1.1 i
  have hb : ∀ i, ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l → Once (trv (dual K) (z i) l h) u := fun i => by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i), N36_2Fin.ae_fit I.h343 I.h344 hK.1 (hR.two i) ho] with h h1 h2 l hl
    rw [h1 l hl]; exact h2 l hl
  filter_upwards [mk_ae I K z L R hK hR, ae_all_iff.2 hb] with h m0 m1 i j hc
  obtain ⟨q, L₀, R₀, a, b, M⟩ := m0 i j hc
  have h1 := fun s t => once_plane (s := s) (t := t) M h2K hc hu (m1 i _ ⟨hc.2.1, hc.2.2.1⟩)
  set d := hst K z L R h i j with hd
  have S0 : Sites q (q 0) := N36_2Fin.site M.sites 0
  by_cases hp : plc d u ∈ range q
  · obtain ⟨m, hm⟩ := hp
    refine ⟨L₀ m, R₀ m, q, L₀, R₀, a, m, ⟨hm ▸ N36_2Fin.site M.sites m, M.geo, M.z, hm, M.wz, rfl⟩, wo_geo h2K M.geo M.sites.dy m⟩
  · obtain ⟨A, B, q', L', R', m, s1, s2, s3, s4, s5, s6⟩ := hO _ q L₀ R₀ d.c (plc d u) hk h2K S0 M.geo hp h1
    obtain ⟨n, n1, n2, n3⟩ := s3 a
    refine ⟨A, B, q', L', R', n, m, ⟨s1, s2, n1.trans M.z, s4, ?_, ?_⟩, ?_⟩
    · rw [n2, n3]; exact M.wz
    · rw [s5, s6]; rfl
    · have := wo_geo h2K s2 s1.dy m
      rwa [s5, s6] at this

end IGBlueprint.Lib.N50_2Fin
