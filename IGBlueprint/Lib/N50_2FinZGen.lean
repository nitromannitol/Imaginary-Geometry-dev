import IGBlueprint.Lib.N50_2FinZOnd
import IGBlueprint.Lib.N50_2FinZOnc

/-!
# Node 50.2, step `LastStep`: the marks with their nets

`Gen k q L R c`: the marks of the contour `c`, with the nets of the rays. `gen_ae`: they exist almost surely. `wls_wl`: the walls at a mark.
`exists_hub`: a point `p` which the contour visits once, and which has small disks, with rays from `p`. `Hub.gen`: then `p` is a mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_11Fin (line Alt properLine)
open IGBlueprint.Lib.N31_2Fin (Nets)
open IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law full_of_realizes)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites Open34_3 smp_of)
open IGBlueprint.Lib.N36_2Fin (Two exists_version smp_eq)
open IGBlueprint.Lib.N29_1 (upSet downSet)

variable {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {p : ℂ} {e e' : ℂ → PlaneRay}

/-- **The marks of the contour with the nets of the rays.** -/
structure Gen (k : ℝ) (q : ℕ → ℂ) (L R : ℕ → Ray) (c : Contour) (e e' : ℂ → PlaneRay) : Prop where
  world : World k e e' (range q)
  full : N32_2Fin.Full e e' (range q) c c.through
  idL : ∀ i, ∃ j : ℤ, L i = ((e (q i)).addIndex j).sequence
  idR : ∀ i, ∃ j : ℤ, R i = ((e' (q i)).addIndex j).sequence
  netL : Nets (N32_1Fin.pth e)
  netR : Nets (N32_1Fin.pth e')
  geo : Geo k q L R c

/-- **The marks exist**, almost surely. -/
theorem gen_ae (h3 : Open34_3) (h4 : Open34_4) (hk : flowing k) {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}
    (hq : distinctDense q) (hD : dyadicSeeds ⊤ ⊆ range q) (h : ∀ i, Two k (q i) (L i) (R i)) :
    ∀ᵐ x ∂plaw (N28_4Fin.sd k), ∃ e e', Gen k q (L · x) (R · x) (ctr k x) e e' := by
  obtain ⟨F, hF⟩ := exists_version hk
  choose L₀ hLm hL hLe using fun i => exists_sample (good hk) hF (q i) (π / 2)
  choose R₀ hRm hR hRe using fun i => exists_sample (good hk) hF (q i) (-π / 2)
  have hP := isProb_plaw (good hk)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray), (∀ i, RaySample (.plane (N28_4Fin.sd k).r) (N28_4Fin.sd k) (plaw (N28_4Fin.sd k)) (q i) θ id (A i)) →
      planeSamples k θ (plaw (N28_4Fin.sd k)) q id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (N28_4Fin.sd k).r) k (plaw (N28_4Fin.sd k)) q (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, hP, ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [N29_11Fin.sd_r hk] at this
    exact this
  filter_upwards [worldStep hk hF (range q) (countable_range q),
      ae_all_iff.2 fun i => sample_ray hk hF (id_law k) (hL i), ae_all_iff.2 fun i => sample_ray hk hF (id_law k) (hR i),
      (N32_2Fin.n32_2 k hk).1.2 (plaw (N28_4Fin.sd k)) q id (fun h i => L₀ i h) (fun h i => R₀ i h) ⟨hq, fam _ L₀ hL, fam _ R₀ hR⟩,
      N36_2Fin.geo_ae h3 h4 hk ⟨hq, hD, mem_range_self 0⟩ h, netsStep hk hF (π / 2), netsStep hk hF (-π / 2),
      ae_all_iff.2 fun i => smp_eq hk (h i).1 (smp_of hk (hL i)), ae_all_iff.2 fun i => smp_eq hk (h i).2 (smp_of hk (hR i))]
      with x W eL eR hc G n1 n2 h1 h2
  choose J hJ using eL
  choose J' hJ' using eR
  exact ⟨_, _, W, full_of_realizes W hq rfl hJ hJ' hc, fun i => ⟨J i, (h1 i).trans (hJ i)⟩, fun i => ⟨J' i, (h2 i).trans (hJ' i)⟩, n1, n2, G⟩

/-- **The walls at a mark** are the rays with the alternating index. -/
theorem wls_wl (W : World k e e' (range q)) (hD : dyadicSeeds ⊤ ⊆ range q) (F : N32_2Fin.Full e e' (range q) c c.through) {i : ℕ} {n m D : ℤ}
    (hn : L i = ((e (q i)).addIndex n).sequence) (hm : R i = ((e' (q i)).addIndex m).sequence)
    (hd : c.onDisks k (wls (L i) (R i)) (q i) .right) (hA : Alt (e (q i)) (e' (q i)) D) : wls (L i) (R i) = wl (e (q i)) (e' (q i)) D := by
  have hi := mem_range_self (f := q) i
  have nE := W.nL _ hi
  have nE' := W.nR _ hi
  have e1 : wls (L i) (R i) = ((e (q i)).sequence, ((e' (q i)).addIndex (m - n)).sequence) := by rw [hn, hm, N34_5Fin.wls_eq nE]
  have e2 : (incidentPair k (wls (L i) (R i)) .right).1.gapRegion (incidentPair k (wls (L i) (R i)) .right).2 = N34_5Fin.Gp e e' (q i) (m - n) := by
    rw [e1]; exact N34_5Fin.gap_eq nE nE' _
  have B := hd.1
  rw [e2] at B
  have hV : (points (c.openSide (q i) .right)).Nonempty := by
    rw [(N32_3Fin.sideStep k e e' _ W hD c _ F _ hi D hA).2.1]
    obtain ⟨x, hx⟩ := N34_5Fin.bd_ne W hi hA (-D + 1)
    refine ⟨_, mem_image_of_mem _ (show x ∈ upSet (line (e' (q i)) (0 + 1 - D)) ∩ downSet (line (e (q i)) (0 + 1)) from ?_)⟩
    unfold N34_5Fin.Bd at hx
    rwa [show (0:ℤ) + 1 - D = -D + 1 by ring, show (0:ℤ) + 1 = -D + 1 + D by ring]
  have hg : (N34_5Fin.Gp e e' (q i) (m - n)).Nonempty := by
    obtain ⟨x, hx⟩ := hV
    obtain ⟨y, hy, -⟩ := B.surjOn hx
    exact ⟨y, hy⟩
  have hn : m - n = -D := N34_5Fin.pin_inj W hi hA hg fun x hx y hy h => B.injOn hx hy (by
    show Complex.exp x + q i = Complex.exp y + q i
    rw [h])
  rw [e1, hn]

/-- **Rays from a new point**, with the disks. -/
theorem exists_hub (G : Gen k q L R c e e') (h2 : 2 < k) (hD : dyadicSeeds ⊤ ⊆ range q) (P : Pin (range q) c c.through p)
    (M : Sm c (c.through p) p) : ∃ x y D 𝒱, Hub k e e' (range q) c c.through p x y D 𝒱 := by
  obtain ⟨𝒱, x, y, ⟨W', -, -⟩, l1, l2, r1, r2, n1, n2⟩ := exists_world' G.world hD G.netL G.netR P.new (P.offL G.world hD G.full) (P.offR G.world hD G.full)
  obtain ⟨D, a1, a2⟩ := near_rys G.world l1 l2 r1 r2 n1 n2
  refine ⟨x, y, D, 𝒱, G.world, hD, G.full, P, M, W', P.full G.world hD G.netL G.netR G.full W', l1, l2, a1, a2, ?_⟩
  rintro _ ⟨i, rfl⟩ s d hd
  obtain ⟨n, hn⟩ := G.idL i
  obtain ⟨m, hm⟩ := G.idR i
  rw [← wls_wl G.world hD G.full hn hm (G.geo.many h2 i .right) hd]
  exact G.geo.many h2 i s

/-- The list with one more point. -/
def cns {X : Type} (a : X) (q : ℕ → X) (n : ℕ) : X := Nat.casesOn n a q

theorem range_cns {X : Type} (a : X) (q : ℕ → X) : range (cns a q) = insert a (range q) := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    cases n
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨n + 1, rfl⟩

/-- **The new point is a mark.** -/
theorem Hub.gen {x y : PlaneRay} {D : ℤ} {𝒱 : Ultrafilter ℂ} (H : Hub k e e' (range q) c c.through p x y D 𝒱) (G : Gen k q L R c e e') (h2 : 2 < k)
    (hq : distinctDense q) : Sites (cns p q) p ∧ Geo k (cns p q) (cns x.sequence L) (cns (y.addIndex (-D)).sequence R) c := by
  have hne : ∀ i, q i ≠ p := fun i h => H.P.new ⟨i, h⟩
  refine ⟨⟨⟨?_, ?_⟩, ?_, 0, rfl⟩, ⟨Function.update e p x, Function.update e' p y, ?_, ?_, ?_, ?_⟩, fun h => absurd h (not_le.2 h2), fun _ i s => ?_⟩
  · exact hq.1.mono (by rw [range_cns]; exact subset_insert _ _)
  · intro m n h
    cases m <;> cases n
    · rfl
    · exact absurd h.symm (hne _)
    · exact absurd h (hne _)
    · exact congrArg _ (hq.2 h)
  · rw [range_cns]; exact H.hD.trans (subset_insert _ _)
  · rw [range_cns]; exact H.W'
  · rw [range_cns]; exact H.F'
  · intro i
    cases i with
    | zero => exact ⟨0, by show x.sequence = ((Function.update e p x p).addIndex 0).sequence; rw [Function.update_self, N26_1Fin.addIndex_zero]⟩
    | succ i => obtain ⟨j, hj⟩ := G.idL i; exact ⟨j, by show L i = ((Function.update e p x (q i)).addIndex j).sequence; rw [Function.update_of_ne (hne i)]; exact hj⟩
  · intro i
    cases i with
    | zero => exact ⟨-D, by show _ = ((Function.update e' p y p).addIndex (-D)).sequence; rw [Function.update_self]; rfl⟩
    | succ i => obtain ⟨j, hj⟩ := G.idR i; exact ⟨j, by show R i = ((Function.update e' p y (q i)).addIndex j).sequence; rw [Function.update_of_ne (hne i)]; exact hj⟩
  · cases i with
    | zero =>
      show c.onDisks k (wls x.sequence (y.addIndex (-D)).sequence) p s
      have : wls x.sequence (y.addIndex (-D)).sequence = wl x y D := by
        have h1 := N34_5Fin.wls_eq (E' := y) (H.W'.nL p (mem_insert _ _) |> fun h => by rwa [Function.update_self] at h) 0 (-D)
        rwa [N26_1Fin.addIndex_zero, sub_zero] at h1
      rw [this]; exact H.onDisks s
    | succ i => exact G.geo.many h2 i s

end IGBlueprint.Lib.N50_2Fin.LastZ
