import IGBlueprint.Lib.N50_2FinIdv
import IGBlueprint.Lib.N50_2FinIdr
import IGBlueprint.Lib.N63_1FinHst

/-!
# Node 50.2, `InnStep`: the host and the field with the exchanged colours

`idt_ae`: the stage of a clean host is the projection of its cut. `ihb_disk`: the disk of the past at the second label is the disk of the future for the
field with the exchanged colours. `ihb_ae`: the field of the host, its cut, its walls and the event of the order, read from the field with the exchanged
colours.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites act)
open IGBlueprint.Lib.N36_2Fin (Two flw swp law_swp measurable_swp inR lawR dk expPacked_dk flp Fit vis)
open IGBlueprint.Lib.N48_1Fin (GeoAt fit_code diskAt_spec past_ae dual_wide)
open IGBlueprint.Lib.N48_2Fin (Env Cut AA gG Fh PE EE lE lb lb_spec cB)

variable {K : ℝ}

/-- **The stage is the projection of the cut**, almost surely. -/
theorem idt_ae (I : Inp) (hK : narrow K) {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} (hR : Rays K z L R) :
    ∀ᵐ h ∂plaw (sd (dual K)), ∀ i j, (hst K z L R h i j).clean → ∃ T, Idt (cut (hst K z L R h i j)) (stage (hst K z L R h i j)) T := by
  have hv := (I.h483 K hK).1
  filter_upwards [mk_ae I K z L R hK hR, siteStep I K z L R hK hR, blo_ae I K z L R hK hR,
    ae_all_iff.2 fun j => low_ae I hK (hR.two j) (rv_ae I hK),
    ae_all_iff.2 fun j => low_ae I hK (hR.two j) (stg_ae hK.1),
    ae_all_iff.2 fun j => low_ae I hK (hR.two j) hv] with h hM hS hB hV hG hf i j hc
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q, θ, B⟩ := hB i j hc
  have G := hG j _ S.walls S.scaled
  obtain ⟨A₀, V⟩ := hV j _ S.walls S.scaled
  have hqV := (N63_1Fin.cut_sw M hc S B G ⟨A₀, V⟩ (hf j _ S.walls S.scaled).2.2.2 (dual_wide hK)).1
  obtain ⟨t1, t2⟩ := V.time hqV
  exact idt_of G.good G.path B.cho.prj V.pole (hf j _ S.walls S.scaled).2.2.2 hqV t1 t2 S.bdd

/-- **The two disks at the second label.** -/
theorem ihb_disk (hK : narrow K) {G : HGraph} {u z : ℂ} {L R : PlaneField → Ray} {h : PlaneField} (p : N48_1Fin.Past K G u L R h)
    (g : GeoAt (dual K) u (L (swp (dual K) h)) (R (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)))
    (hu : z ∈ points ((ctr (dual K) h).openSide u .left)) :
    EqOn ((diskAt (dual K) (wls (L h) (R h)) .left (z - u)).chartAt u)
      ((diskAt (dual K) (wls (L (swp (dual K) h)) (R (swp (dual K) h))) .right (z - u)).chartAt u) (closure half) ∧
    (diskAt (dual K) (wls (L h) (R h)) .left (z - u)).lowerField (dual K) u (N34_5Fin.sec (dual K) (fun _ : ℕ => L) 0 h) =
      signedIn (dual K) ((diskAt (dual K) (wls (L (swp (dual K) h)) (R (swp (dual K) h))) .right (z - u)).unsigned (dual K) u
        (N34_5Fin.sec (dual K) (fun _ : ℕ => L) 0 (swp (dual K) h))) := by
  obtain ⟨h1, -, h2, -⟩ := p.disk hK g hu
  refine ⟨fun x hx => ?_, h2⟩
  have h3 := congrFun (congrArg (fun a : Window × SphereMap × ℝ => a.2.1) h1) x
  change (if x ∈ closure half then _ else pole) = if x ∈ closure half then dk _ (if x ∈ closure half then _ else pole) else pole at h3
  rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx] at h3
  exact congrArg (translate u) ((congrArg expPacked h3).trans (expPacked_dk _ _))

/-- The label of the first point in the chart of the disk. -/
theorem ihb_lab {l l' : Lens} {u z : ℂ} (h : Extended (l'.chartAt u) half (vis l' u)) (hz : z ∈ points (l'.window u))
    (he : EqOn (l.chartAt u) (l'.chartAt u) (closure half)) :
    value (InverseOn (l.chartAt u ∘ exchange) half (pt z)) = lb l' u z := by
  obtain ⟨h1, h2⟩ := lb_spec h hz
  have h0 : ∀ {x : Sph}, x ∈ half → exchange x ∈ half := fun hx => exch_half hx
  have h3 : pt (lb l' u z) ∈ half := ⟨_, h1, rfl⟩
  have h4 : ∃ x, x ∈ half ∧ (l.chartAt u ∘ exchange) x = pt z := ⟨_, h3, (he (subset_closure (h0 h3))).trans h2⟩
  obtain ⟨h5, h6⟩ := Classical.epsilon_spec h4
  have h7 : l'.chartAt u (exchange (InverseOn (l.chartAt u ∘ exchange) half (pt z))) = pt z := (he (subset_closure (h0 h5))).symm.trans h6
  have h8 := h.1.2.2.1.injOn (h0 h5) (h0 h3) (h7.trans h2.symm)
  have h9 := congrArg exchange h8
  rw [N3_2.exchange_exchange, N3_2.exchange_exchange] at h9
  exact congrArg value h9

/-- **The two labels in the field with the exchanged colours.** -/
structure Ihb (K : ℝ) (b : ℕ) (q : ℕ → ℂ) (L' R' : ℕ → PlaneField → Ray) (z : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (i j a : ℕ) (h : PlaneField) : Prop where
  iff : h ∈ inR (dual K) (z i) (z j) ↔ swp (dual K) h ∈ EE K b q L' R' a b
  ord : h ∈ inR (dual K) (z i) (z j) ↔ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)
  fld : h ∈ inR (dual K) (z i) (z j) → (hst K z L R h i j).v = gG K b q L' R' a (swp (dual K) h)
  cut : h ∈ inR (dual K) (z i) (z j) → cut (hst K z L R h i j) = AA K (plainFill K) b q L' R' a b (swp (dual K) h)
  wz : wls (L i h) (R i h) = flp (N34_5Fin.wal L' R' b (swp (dual K) h))
  wz' : N34_5Fin.wal L' R' b (swp (dual K) h) = flp (wls (L i h) (R i h))
  wu : wls (L j h) (R j h) = flp (N34_5Fin.wal L' R' a (swp (dual K) h))
  wu' : N34_5Fin.wal L' R' a (swp (dual K) h) = flp (wls (L j h) (R j h))

theorem ihb_ae {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L' R' : ℕ → PlaneField → Ray} (E : Env K (plainFill K) F q L' R')
    {z : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {i j a b : ℕ} (ha : q a = z j) (hb : q b = z i)
    (e1 : L i =ᵐ[plaw (sd (dual K))] L' b) (e2 : R i =ᵐ[plaw (sd (dual K))] R' b) (e3 : L j =ᵐ[plaw (sd (dual K))] L' a)
    (e4 : R j =ᵐ[plaw (sd (dual K))] R' a) : ∀ᵐ h ∂plaw (sd (dual K)), Ihb K b q L' R' z L R i j a h := by
  have B := E.base b
  have hm := (N48_3Fin.mp_swp E).quasiMeasurePreserving
  have hp := fun c => past_ae E.h4 E.nar E.fill.cont (L := L' c) (R := R' c) ⟨(B.left c).2, (B.right c).2⟩
  filter_upwards [e1, e2, e3, e4, B.geo, hm.ae B.geo, hp a, hp b] with h h1 h2 h3 h4 G G' pa pb
  have hsa := N36_2Fin.site B.sites a
  have hsb := N36_2Fin.site B.sites b
  have r1 : h ∈ inR (dual K) (z i) (z j) ↔ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j) := by
    have := G.prj_act hsa b
    rw [ha, hb] at this; exact this.symm
  have r2 : z i ∈ points ((ctr (dual K) h).openSide (z j) .left) ↔ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j) := by
    obtain ⟨_, _, _, W, _, _⟩ := G.world
    have h5 := N48_2Fin.left_eq G hsb a
    have h6 := W.thru.val _ (mem_range_self b)
    have h7 := W.once _ (mem_range_self b)
    rw [ha] at h5
    rw [hb] at h6 h7
    rw [h5]
    constructor
    · intro h8
      by_contra h9
      exact h8 ⟨_, not_lt.1 h9, h6⟩
    · rintro h8 ⟨r, hr, e⟩
      rw [h7 r e] at hr
      exact absurd h8 (not_lt.2 hr)
  have r3 : (ctr (dual K) (swp (dual K) h)).openSide (z j) .right = (ctr (dual K) h).openSide (z j) .left := by rw [← ha]; exact pa.turn.opn
  have r4 : swp (dual K) h ∈ act (dual K) (q b) q a ↔ z i ∈ points ((ctr (dual K) h).openSide (z j) .left) := by
    have := G'.prj_act hsb a
    rw [← r3, ← ha, ← hb]; exact this
  have r5 : swp (dual K) h ∈ act (dual K) (q b) q a → q b ∈ points ((lE K b q L' R' a (swp (dual K) h)).window (q a)) :=
    fun h => (N34_5Fin.mark_lens hsb G' h).2
  have key : h ∈ inR (dual K) (z i) (z j) → swp (dual K) h ∈ act (dual K) (q b) q a := fun h => r4.2 (r2.2 (r1.1 h))
  have g : GeoAt (dual K) (q a) (L' a (swp (dual K) h)) (R' a (swp (dual K) h)) (ctr (dual K) (swp (dual K) h)) := ⟨q, _, _, a, G', rfl, rfl, rfl⟩
  have r6 := fun hin : h ∈ inR (dual K) (z i) (z j) => ihb_disk E.nar pa g (z := q b) (by rw [ha, hb]; exact r2.2 (r1.1 hin))
  have r7 : h ∈ inR (dual K) (z i) (z j) → (hst K z L R h i j).v = gG K b q L' R' a (swp (dual K) h) := fun hin => by
    have h5 := (r6 hin).2
    rw [← h3, ← h4] at h5
    refine Eq.trans ?_ h5
    show (diskAt (dual K) (wls (L j h) (R j h)) .left (z i - z j)).lowerField (dual K) (z j) ((L j h).groundField (.flow (dual K) 0 0) h) = _
    rw [← ha, ← hb]
    show _ = (diskAt (dual K) (wls (L j h) (R j h)) .left (q b - q a)).lowerField (dual K) (q a) ((L' a h).groundField (.flow (dual K) 0 0) h)
    rw [← h3]
  obtain ⟨-, -, -, w1, w2, -⟩ := pa.lens E.nar
  obtain ⟨-, -, -, w3, w4, -⟩ := pb.lens E.nar
  refine ⟨⟨fun hin => ⟨key hin, r5 (key hin)⟩, fun hin => r1.2 (r2.1 (r4.1 hin.1))⟩, r1, r7, fun hin => ?_, ?_, ?_, ?_, ?_⟩
  · have h5 : (hst K z L R h i j).qV = lb (lE K b q L' R' a (swp (dual K) h)) (q a) (q b) := by
      refine Eq.trans ?_ (ihb_lab (N36_2Fin.disk_data G' (N34_5Fin.mark_lens hsb G' (key hin)).1).1 (r5 (key hin)) (r6 hin).1)
      show value (InverseOn ((diskAt (dual K) (wls (L j h) (R j h)) .left (z i - z j)).chartAt (z j) ∘ exchange) half (pt (z i))) = _
      rw [← ha, ← hb, h3, h4]
    show (pairedFill K (hst K z L R h i j).v).byLabel (hst K z L R h i j).qV = _
    rw [h5, r7 hin]; rfl
  · rw [h1, h2]; exact w4
  · rw [h1, h2]; exact w3
  · rw [h3, h4]; exact w2
  · rw [h3, h4]; exact w1

end IGBlueprint.Lib.N50_2Fin
