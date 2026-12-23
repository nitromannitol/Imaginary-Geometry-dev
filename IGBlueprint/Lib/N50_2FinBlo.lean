import IGBlueprint.Lib.N50_2FinTrn
import IGBlueprint.Lib.N50_2FinSit
import IGBlueprint.Lib.N48_1FinPos
import IGBlueprint.Lib.N48_4FinChd
import IGBlueprint.Lib.N9_4FinLnd

/-!
# Node 50.2: the block of the lower disk

`Blo d Q θ`: the lower disk of the host `d`, with the label `u` at the origin: the reversed filling is the contour in this disk (`Blk`), the
critical chord is its projection to the pole (`Cho`), and near the pole there are boundary points which only this disk visits before `u` (`Door`).
`blo_ae`: this holds almost surely for each clean host.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites sheet_pos)
open IGBlueprint.Lib.N36_2Fin (Two flw vis)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N48_4Fin (Blk Cho Door Str Cof)
open IGBlueprint.Lib.N48_1Fin (Ord)

variable {K : ℝ} {d : Host} {h : PlaneField}

/-- The two walls of the past are in order. -/
def Wo (k : ℝ) (w : Walls) : Prop :=
  Below (incidentPair k w .left).1.pos (incidentPair k w .left).2.pos ∧
    Below (incidentPair k w .left).2.pos (deck 1 ∘ (incidentPair k w .left).1.pos)

theorem wo_of {k : ℝ} {A B : PlaneRay} {n : ℤ} (nA : Nice A) (nB : Nice B) (o : Ord A B n) : Wo k (A.sequence, (B.addIndex n).sequence) := by
  have e1 : (incidentPair k (A.sequence, (B.addIndex n).sequence) .left).1.pos = line A 0 := by
    have := sheet_pos nA (Seed.flow k 0 0) (π / 2) 0 0
    rw [N26_1Fin.addIndex_zero, add_zero] at this
    exact this
  have e2 : (incidentPair k (A.sequence, (B.addIndex n).sequence) .left).2.pos = line B (n + 1) := sheet_pos nB _ _ _ _
  unfold Wo
  rw [e1, e2]
  refine ⟨o.2, ?_⟩
  have h1 := N29_9Fin.below_shift (properLine nB n) (properLine nA 0) o.1 1
  have h2 : deck 1 ∘ line B n = line B (n + 1) := by funext t; exact (line_add B n 1 t).symm
  rwa [h2] at h1

theorem wo_ae {k : ℝ} (hk : flowing k) {z : ℂ} {L R : PlaneField → Ray} (T : Two k z L R) :
    ∀ᵐ h ∂plaw (sd k), Wo k (wls (L h) (R h)) := by
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  have hL' : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z (π / 2) id L := by rw [← N36_2Fin.per hk]; exact T.1
  have hR' : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z (-π / 2) id R := by rw [← N36_2Fin.per hk]; exact T.2
  filter_upwards [N48_1Fin.ae_two hk hF hL' hR'] with h ⟨i, j, T'⟩
  rw [T'.walls]
  exact wo_of T'.nA T'.nB T'.ord

/-- **The critical chord is the projection of the reversed filling.** -/
theorem cho_ae (I : Inp) (hK : narrow K) :
    ∀ᵐ g ∂(criticalPair K).field K, ∃ Q, Cho (pairedFill K g) (graphPath K (criticalPair K) g) Q := by
  have hK0 : 0 < K := by linarith [hK.1]
  have h1 := N9_4Fin.ae_field hK0 (N3_2.ordered_adj (crit K) (crit K)) (N38_4Fin.critical_facts hK)
  filter_upwards [(I.h483 K hK).1, h1] with g a a3
  obtain ⟨a1, a2, -⟩ := a
  have hC := N48_4Fin.chd_of_facts a3
  have hm1 : (1:ℝ) ∈ (pairedFill K g).times pole := a2 ▸ rfl
  have e1 : (pairedFill K g).run 1 = pole := hm1.2
  have h0 : pole ≠ (pairedFill K g).start := fun h => by
    have : (0:ℝ) ∈ (pairedFill K g).times pole := ⟨⟨le_rfl, zero_le_one⟩, h.symm⟩
    have h2 : (0:ℝ) ∈ ({1} : Set ℝ) := a2 ▸ this
    exact zero_ne_one h2
  have hm : pole ∈ (pairedFill K g).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, e1⟩
  obtain ⟨Q, hQ⟩ := (N36_2Fin.projects_iff hm h0).1 a1
  have ef : (pairedFill K g).firstTime {pole} = 1 := by
    obtain ⟨-, h2, h3, -⟩ := N36_2Fin.first_facts hm h0
    have : (pairedFill K g).firstTime {pole} ∈ (pairedFill K g).times pole := ⟨h2, h3⟩
    have h4 : (pairedFill K g).firstTime {pole} ∈ ({1} : Set ℝ) := a2 ▸ this
    exact h4
  rw [ef] at hQ
  exact ⟨Q, hQ, hC.real⟩

/-- **The block of the lower disk.** -/
structure Blo (d : Host) (Q : ℝ → ℝ) (θ : unitInterval → ℝ) : Prop where
  blk : Blk (trc d.c d.u) (d.V.chartAt 0 ∘ exchange) (points (d.V.window 0)) (pairedFill d.K d.v) θ
  cho : Cho (pairedFill d.K d.v) (graphPath d.K (criticalPair d.K) d.v) Q
  door : Door (trc d.c d.u) (d.V.chartAt 0 ∘ exchange) θ
  area : (trc d.c d.u).atArea
  first : Blk.First (trc d.c d.u)
  conv : Blk.Conv (trc d.c d.u)
  low : d.V.lowerBlock d.u d.c = pairedFill d.K d.v
  ord : d.V.orderedBlock d.u (d.c.outward d.u .left)

theorem trc_area {c : Contour} (h : c.atArea) (u : ℂ) : (trc c u).atArea := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  refine ⟨⟨h1.sub continuous_const, ?_, ?_⟩, fun w => ?_, fun s t hst => ?_⟩
  · refine (((N5_2.continuous_translate (-u)).tendsto pole).comp h2).congr fun t => ?_
    show pt (c.η t + -u) = pt (c.η t - u); rw [sub_eq_add_neg]
  · refine (((N5_2.continuous_translate (-u)).tendsto pole).comp h3).congr fun t => ?_
    show pt (c.η t + -u) = pt (c.η t - u); rw [sub_eq_add_neg]
  · obtain ⟨t, ht⟩ := h4 (w + u)
    exact ⟨t, by show c.η t - u = w; rw [ht, add_sub_cancel_right]⟩
  · rw [← h5 s t hst]
    have : (trc c u).interval s t = (fun w => w + u) ⁻¹' c.interval s t := by
      ext w
      constructor
      · rintro ⟨r, hr, e⟩
        have e : c.η r - u = w := e
        exact ⟨r, hr, by show c.η r = w + u; rw [← e, sub_add_cancel]⟩
      · rintro ⟨r, hr, e⟩
        have e : c.η r = w + u := e
        exact ⟨r, hr, by show c.η r - u = w; rw [e, add_sub_cancel_right]⟩
    rw [this]
    exact measure_preimage_add_right volume u _

theorem trc_im {c : Contour} (u : ℂ) (S : Set ℝ) : (trc c u).η '' S = (Homeomorph.subRight u) '' (c.η '' S) := by
  rw [← image_comp]; rfl

theorem trc_rm {c : Contour} (u : ℂ) (S : Set ℝ) (w : ℂ) : connectedComponentIn (((trc c u).η '' S)ᶜ) w =
    (Homeomorph.subRight u) '' connectedComponentIn (c.η '' S)ᶜ (w + u) := by
  by_cases h : w + u ∈ (c.η '' S)ᶜ
  · rw [(Homeomorph.subRight u).image_connectedComponentIn h, trc_im, image_compl_eq (Homeomorph.subRight u).bijective]
    congr 1; exact (add_sub_cancel_right w u).symm
  · rw [connectedComponentIn_eq_empty h, image_empty, connectedComponentIn_eq_empty]
    rw [trc_im]
    refine fun h' => h fun ⟨r, hr, e⟩ => h' ⟨w + u, ⟨r, hr, e⟩, add_sub_cancel_right w u⟩

theorem trc_conv {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {v u : ℂ} {k : ℝ} (hS : Sites q v) (G : Geo k q L R c) : Blk.Conv (trc c u) := by
  rintro t U ⟨w, hw, rfl⟩ a b x y ha hb h1 h2 h3
  rw [trc_rm] at ha hb ⊢
  have hw' : w + u ∈ (c.η '' Iic t)ᶜ := fun ⟨r, hr, e⟩ => hw ⟨r, hr, by show c.η r - u = w; rw [e, add_sub_cancel_right]⟩
  have key : ∀ r, (trc c u).η r ∈ (Homeomorph.subRight u) '' connectedComponentIn (c.η '' Iic t)ᶜ (w + u) ↔
      c.η r ∈ connectedComponentIn (c.η '' Iic t)ᶜ (w + u) := fun r =>
    (Homeomorph.subRight u).injective.mem_set_image
  obtain ⟨r, r1, r2, r3⟩ := N36_2Fin.uni hS G ⟨_, hw', rfl⟩ ((key a).1 ha) ((key b).1 hb) h1 h2 h3
  exact ⟨r, r1, r2, (key r).2 r3⟩

/-- The chart at the origin. -/
theorem ext_zero {l : Lens} {u : ℂ} (h : Extended (l.chartAt u) half (vis l u)) : Extended (l.chartAt 0) half (vis l 0) := by
  have ew : points (l.window 0) = (fun w => w - u) '' points (l.window u) := by
    ext w
    constructor
    · exact fun hw => ⟨w + u, win_tr hw, add_sub_cancel_right w u⟩
    · rintro ⟨v, hv, rfl⟩
      rw [N34_5FinPrj.points_window] at hv ⊢
      obtain ⟨x, hx, rfl⟩ := hv
      exact ⟨x, hx, by show x + 0 = x + u - u; ring⟩
  have ec : l.chartAt 0 = translate (-u) ∘ l.chartAt u := by
    funext x
    exact ((congrArg (translate (-u)) (chart_tr l u x)).trans (congrFun (N15_4Fin.translate_back u) _)).symm
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  have ct := N5_2.continuous_translate (-u)
  refine ⟨⟨h1, ?_, ?_, ?_, fun z hz hne => ?_⟩, ?_⟩
  · show IsRegion (pt '' points (l.window 0))
    rw [ew]; exact N29_8Prop.isRegion_shL h2 (l.window u).2 u
  · rw [ec]
    refine BijOn.comp (t := vis l u) ?_ h3
    refine ⟨?_, (N27_3Fin.translate_inj _).injOn, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨w - u, ew ▸ ⟨w, hw, rfl⟩, by show _ = pt (w + -u); rw [sub_eq_add_neg]⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨pt (w + u), ⟨_, win_tr hw, rfl⟩, by show pt (w + u + -u) = pt w; rw [add_neg_cancel_right]⟩
  · rw [ec]; exact ct.comp_continuousOn h4
  · have h7 : l.chartAt u (pt z) ≠ pole := fun e => N36_2Fin.pole_vis u (e ▸ h3.mapsTo hz)
    have h8 := h5 z hz h7
    have h9 : ∀ᶠ w in 𝓝 z, localCoord (l.chartAt 0) w = localCoord (l.chartAt u) w - u := by
      have hz' : z ∈ H := by obtain ⟨w, hw, e⟩ := hz; exact OnePoint.coe_injective e ▸ hw
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz'] with w hw
      have h10 : l.chartAt u (pt w) ≠ pole := fun e => N36_2Fin.pole_vis u (e ▸ h3.mapsTo ⟨w, hw, rfl⟩)
      have h11 := chart_back (N14_2Fin.pt_value_eq h10).symm
      show value (l.chartAt 0 (pt w)) = value (l.chartAt u (pt w)) - u
      rw [h11]; rfl
    exact (h8.sub_const u).congr_of_eventuallyEq h9
  · rw [ec]; exact ct.comp_continuousOn h6

/-- The order of the walls gives the relative index of the two rays. -/
theorem alt_of {a b : PlaneRay} (ha : Nice a) (hb : Nice b) {j : ℤ} (h1 : Below (line a 0) (line b j))
    (h2 : Below (line b j) (deck 1 ∘ line a 0)) : N29_11Fin.Alt a b (1 - j) := by
  have e1 : deck 1 ∘ line a 0 = line a 1 := by funext t; exact (line_add a 0 1 t).symm
  have e2 : deck 1 ∘ line b j = line b (j + 1) := by funext t; exact (line_add b j 1 t).symm
  rw [e1] at h2
  have h3 := N29_9Fin.below_shift (properLine ha 0) (properLine hb j) h1 1
  rw [e1, e2] at h3
  refine N29_11Fin.alt_of_between ha hb ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨(N29_5Fin.mem_closure_upSet (properLine hb j)).2 (h2.up (properLine ha 1) t),
    (N29_5Fin.mem_closure_downSet (properLine hb (j + 1))).2 (h3.down (properLine ha 1) t)⟩

/-- **The block**, in one realization. -/
theorem blo_det {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} (M : Mk d q L R a b) (h2K : 2 < d.k) (hw : Wo d.k (d.b.walls d.j)) (S : Site d)
    (low : d.V.lowerBlock d.u d.c = pairedFill d.K d.v) {Q : ℝ → ℝ} (hQ : Cho (pairedFill d.K d.v) (graphPath d.K (criticalPair d.K) d.v) Q) :
    ∃ θ, Blo d Q θ := by
  have DV : d.c.onDisks d.k (d.b.walls d.j) d.u .left := by
    have := M.geo.many h2K b .left
    rw [M.wu, M.u] at this; exact this
  obtain ⟨g1, g2, g3, g4⟩ := DV.2.2 _ S.walls
  obtain ⟨E, E', W, F, hE, hE'⟩ := M.geo.world
  have hu : d.u ∈ range q := M.u ▸ mem_range_self b
  have hm : ∀ t, d.c.η t = d.u ↔ t = d.c.through d.u := fun t => ⟨F.once _ hu t, fun h => h ▸ F.thru.val _ hu⟩
  obtain ⟨θ, B⟩ := exists_blk_at F.area hm S.walls.1.1 g1 (ext_zero g2.1) g2.1 g4
  obtain ⟨n, hn⟩ := hE b
  obtain ⟨m, hm'⟩ := hE' b
  have nE := W.nL _ hu
  have nE' := W.nR _ hu
  have hwl : d.b.walls d.j = ((E d.u).sequence, ((E' d.u).addIndex (m - n)).sequence) := by
    rw [← M.wu, hn, hm', M.u, N34_5Fin.wls_eq nE]
  set A := (incidentPair d.k (d.b.walls d.j) .left).1 with hA
  set P := (incidentPair d.k (d.b.walls d.j) .left).2 with hP
  have eA : A.pos = line (E d.u) 0 := by
    have := sheet_pos nE (Seed.flow d.k 0 0) (π / 2) 0 0
    rw [N26_1Fin.addIndex_zero, add_zero] at this
    rw [hA, hwl]; exact this
  have eP : P.pos = line (E' d.u) (m - n + 1) := by rw [hP, hwl]; exact sheet_pos nE' _ _ _ _
  have h1 : Below A.pos P.pos := hw.1
  have h2 : Below P.pos (deck 1 ∘ A.pos) := hw.2
  have hd := alt_of nE nE' (eA ▸ eP ▸ h1) (eA ▸ eP ▸ h2)
  have hS : Str A P := by
    refine ⟨eA ▸ properLine nE 0, eP ▸ properLine nE' _, h1, h2, ?_, ?_⟩
    · rw [eA, eP]
      exact fun u v huv h => W.sw.noRun hu hu _ (properLine nE 0).cont (N29_11Fin.prj_line nE 0 _) _ u v huv h
    · rw [eA, eP]
      exact fun u v huv h => W.noRun hu hu _ (properLine nE' _).cont (N29_11Fin.prj_line nE' _ _) 0 u v huv h
  obtain ⟨s₀, s₁, t₀, t₁, C⟩ := hS.cof S.walls.1
  have hG : points d.V.dom ⊆ N29_1.upSet A.pos ∩ N29_1.downSet P.pos := by
    obtain ⟨x, -, e⟩ := S.walls.1.2.1
    rw [e]; exact connectedComponentIn_subset _ _
  have hdoor := door_at W (N32_1Fin.dense_dy.mono M.sites.dy) F hu hd hS eA (by rw [eP]; congr 1; ring) S.walls.1.1 g1 hG C B.cont
    fun t ht hx => B.ran t (by rw [trc_through]; exact ht) (by
      rw [N34_5FinPrj.points_window]
      obtain ⟨v, hv, e⟩ := hx
      exact ⟨_, ⟨v, hv, rfl⟩, by show Complex.exp v + 0 = d.c.η t - _; rw [add_zero]; exact e⟩)
  refine ⟨θ, low ▸ B, hQ, hdoor, trc_area F.area _, ⟨?_, fun t ht h => ?_⟩, trc_conv M.sites M.geo, low, g4⟩
  · rw [trc_through]; show d.c.η _ - d.u = 0; rw [(hm _).2 rfl, sub_self]
  · rw [trc_through] at ht
    exact ht.ne ((hm t).1 (sub_eq_zero.1 h))

/-- **The block**, almost surely. -/
theorem blo_ae (I : Inp) : Every fun d => ∃ Q θ, Blo d Q θ := by
  intro K z L R hK hR
  have hk := flw hK.1
  have h2K := N48_1Fin.dual_wide hK
  filter_upwards [mk_ae I K z L R hK hR, siteStep I K z L R hK hR, ae_all_iff.2 fun j => wo_ae hk (hR.two j),
    ae_all_iff.2 fun j => low_ae I hK (hR.two j) (cho_ae I hK),
    ae_all_iff.2 fun j => N48_1Fin.past_ae I.h344 hK (N48_3Fin.fill_dev hK.1 I.h362).cont (hR.two j)] with h hM hS hW hC hP i j hc
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨N, -, -, -, -, H⟩ := (hP j).lens hK
  obtain ⟨-, -, e⟩ := H _ S.walls S.scaled
  obtain ⟨Q, hQ⟩ := hC j _ S.walls S.scaled
  obtain ⟨θ, B⟩ := blo_det M h2K (hW j) S e hQ
  exact ⟨Q, θ, B⟩

end IGBlueprint.Lib.N50_2Fin
