import IGBlueprint.Lib.N69_2FinGapFst

/-!
# Node 69.2, `GapStep`: one cell on the fibres

`Nic`: what is used of a field. `cell_at`: for a field `g` and a code `c` of a cell of the copy, the round cell of the lifted band and its field.
**`mean_ae`**: under a law `J` on which the record and the walks are constant, the mean given the banks, read in the cell, is that of the word of the code.
**`piece_fib`**: on a fibre of the banks the piece of the lifted path in the cell is the piece of the chord of the copy.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_3Fin
open IGBlueprint.Lib.N66_1Fin (Arm)
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N47_2FinLaw (Cod Rel Drn)
open IGBlueprint.Lib.N47_2Fin (gaps)

variable {K : ℝ} {w : Word} {u : ℂ} {i n : ℕ} {c : Cod} {p : Word × ℝ} {l : ℝ} {Ψ : SphereMap}

/-- What is used of a field. -/
structure Nic (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop where
  gd : Gd K w u g
  ord : (geometricBanks K w u g).ordered (fullLift K w u g)
  occ : ∃ X, (geometricBanks K w u g).occupiedAt u X
  tame : N66_1Fin.Tame u (geometricBanks K w u g)

section Same

variable {a a' : Arrival} (h : SameRecord.sameSetting a a') (hs : a.stem = a'.stem)
include h hs

theorem ga_same (j : ℕ) : ga a j = ga a' j := by unfold ga; rw [Rm_same h, hs]
theorem be_same (j : ℕ) : be a j = be a' j := by funext z; unfold be; rw [Rm_same h, alp_same h, hs]
theorem roF_same (j : ℕ) : roF a j c = roF a' j c := by funext z; unfold roF; rw [ga_same h hs]
theorem alF_same (j : ℕ) : alF a j c = alF a' j c := by funext z; unfold alF; rw [be_same h hs, roF_same h hs]
theorem celF_same (j : ℕ) : celF (K := K) u a j Ψ c = celF (K := K) u a' j Ψ c := by unfold celF; rw [be_same h hs, outF_same h]

end Same

theorem conf_congr {f f' : ℂ → ℂ} (h : Conf f) (e : EqOn f' f H) : Conf f' := ⟨h.hol.congr e, h.inj.congr e.symm, h.maps.congr e.symm⟩

/-- Fields with one record. -/
theorem rec_eq {g g' : HField} (hg : g ∈ Reg K w u) (hg' : g' ∈ Reg K w u) (h : vee K w u i g = vee K w u i g') :
    SameRecord.sameSetting (low K w u g) (low K w u g') ∧ (low K w u g).stem = (low K w u g').stem ∧ (low K w u g).index = (low K w u g').index ∧
      cpyN (low K w u g) i = cpyN (low K w u g') i ∧ stC K w u i g = stC K w u i g' ∧ wkC K w u i g = wkC K w u i g' := by
  rw [vee_in hg, vee_in hg'] at h
  have h1 := (Prod.ext_iff.1 h).2
  have h2 := (Prod.ext_iff.1 h1).1
  have hs : SameRecord.sameSetting (low K w u g) (low K w u g') := ⟨rfl, rfl, rfl, h2⟩
  exact ⟨hs, congrArg Prod.fst h2, SameRecord.index_eq hs, (stC_same h2).2, (stC_same h2).1, (Prod.ext_iff.1 h1).2⟩

/-- **The cell of the lifted band at a field.** -/
theorem cell_at (hK : narrow K) (hu : u ∈ H) {g : HField} (h : Nic K w u g) (hg : g ∈ Reg K w u)
    (hc : Rel K p (wkC K w u i g).1 (wkC K w u i g).2 n c) (hD : c.cham ∈ gaps (wlkV K (low K w u g) (cpyN (low K w u g) i)))
    (hS : StemGood u (low K w u g) (stm K w u g) l) (hU : Unfold u (low K w u g) (stm K w u g) l Ψ) :
    let a := low K w u g
    let j := cpyN a i
    let d := celF (K := K) u a j Ψ c
    c.cham.image (outF a j Ψ) ∈ (geometricBanks K w u g).disks ∧ Cel K u (geometricBanks K w u g) (c.cham.image (outF a j Ψ)) d ∧
      N57_2Fin.Cht u d (localCoord d.f) ∧ EqOn (rh d u) (roF a j c) H ∧ EqOn (ah d u) (alF a j c) H ∧
      d.coverField K u g = c.act K (fdC K w u i g) ∧
      ∀ g' : HField, coordField hWin (rh d u) (ah d u) (chi K) g' = coordField hWin (roF a j c) (alF a j c) (chi K) g' := by
  intro a j d
  have hgap : gapV a j ≠ 0 := gap_ne hS.slit.mid
  have hB := h.gd.bank (h.gd.gen hg) l Ψ hS hU j (min_le_right _ _)
  have hT := own_tri rfl (h.gd.own hg j (min_le_right _ _))
  obtain ⟨k1, k2⟩ := celF_cel hK.1 hS.slit hgap hU hT h.ord hB hc hD
  obtain ⟨X, ho⟩ := h.occ
  have hcht : N57_2Fin.Cht u d (localCoord d.f) := N66_1Fin.cht hu ho k1 k2.fits
  have e1 := celF_rh hS.slit hgap hu hU hc hcht
  have e2 := celF_ah hS.slit hgap hu hU hc hcht
  refine ⟨k1, k2, hcht, e1, e2, celF_field hS.slit hgap rfl rfl hU hc, fun g' => ?_⟩
  exact N42_1Fin.pullAdd_congr e1 (fun z hz => by show -chi K * _ = -chi K * _; rw [e2 hz]) g'

/-- The cell at a field with the record of `g₀`. -/
theorem cell_near (hK : narrow K) (hu : u ∈ H) {g g₀ : HField} (hg₀ : g₀ ∈ Reg K w u) (a1 : Nic K w u g) (a2 : g ∈ Reg K w u) (a3 : vee K w u i g = vee K w u i g₀)
    (hc : Rel K p (wkC K w u i g₀).1 (wkC K w u i g₀).2 n c) (hD : c.cham ∈ gaps (wlkV K (low K w u g₀) (cpyN (low K w u g₀) i)))
    {ρ : ℂ → ℂ} {α : ℂ → ℝ} (eρ : ρ = roF (low K w u g₀) (cpyN (low K w u g₀) i) c) (eα : α = alF (low K w u g₀) (cpyN (low K w u g₀) i) c) :
    ∃ d C, C ∈ (geometricBanks K w u g).disks ∧ Cel K u (geometricBanks K w u g) C d ∧ N57_2Fin.Cht u d (localCoord d.f) ∧ EqOn (rh d u) ρ H ∧
      EqOn (ah d u) α H ∧ d.coverField K u g = c.act K (fdC K w u i g) := by
  obtain ⟨b1, b2, -, b4, -, b6⟩ := rec_eq a2 hg₀ a3
  obtain ⟨-, l, Ψ, hS, hU⟩ := a1.gd.lift hu a2
  have eW : wlkV K (low K w u g) (cpyN (low K w u g) i) = wlkV K (low K w u g₀) (cpyN (low K w u g₀) i) := by
    funext s
    cases s
    · exact congrArg Prod.fst b6
    · exact congrArg Prod.snd b6
  have hc' : Rel K p (wkC K w u i g).1 (wkC K w u i g).2 n c := by rw [b6]; exact hc
  have hD' : c.cham ∈ gaps (wlkV K (low K w u g) (cpyN (low K w u g) i)) := by rw [eW]; exact hD
  have eρ' : ρ = roF (low K w u g) (cpyN (low K w u g) i) c := by rw [eρ, roF_same b1 b2, b4]
  have eα' : α = alF (low K w u g) (cpyN (low K w u g) i) c := by rw [eα, alF_same b1 b2, b4]
  rw [eρ', eα']
  have h := cell_at hK hu a1 a2 hc' hD' hS hU
  exact ⟨celF (K := K) u (low K w u g) (cpyN (low K w u g) i) Ψ c, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **The mean given the banks, in a cell.** -/
theorem mean_ae (hK : narrow K) (hu : u ∈ H) {J : Measure HField} [IsProbabilityMeasure J] {q : Curve → Curve} {T₀ : HField → HField} {E : HField → HField}
    {ρ : ℂ → ℂ} {α : ℂ → ℝ} {v : Word}
    (h1 : ∀ᵐ g ∂J, Nic K w u g ∧ ∃ d C, C ∈ (geometricBanks K w u g).disks ∧ Cel K u (geometricBanks K w u g) C d ∧ N57_2Fin.Cht u d (localCoord d.f) ∧
      EqOn (rh d u) ρ H ∧ EqOn (ah d u) α H ∧ d.coverField K u g = E g) (hq : ∀ Y, Arm u Y → q Y = Y.map (coverOut u))
    (hF : AEMeasurable (Bh K w u q T₀) J) (hch : ∀ φ : HTest, ∀ᵐ g ∂J, condExp (readSigma J (Bh K w u q T₀)) J (fun x : HField => cis (x φ)) g =
      charGaussian (signedIn (dual K) (T₀ g) φ) (greenCov (H \ Sb (Bh K w u q T₀ g)) φ φ)) (ho : ∀ᵐ g ∂J, IsOpen (H \ Sb (Bh K w u q T₀ g)))
    (hL : HasLawOn J E (v.field K)) :
    ∀ᵐ g ∂J, coordField hWin ρ α (chi K) (signedIn (dual K) (T₀ g)) = regular hWin (v.mean K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨g₁, a1, d, C, k1, k2, k3, k4, k5, -⟩ := h1.exists
  have hρ : Conf ρ := conf_congr (rh_conf hu k3) k4.symm
  have ha : Lift H ρ α := by
    have h2 := N6_4Fin.lift_congr (ah_lift hu k3 k2.lift) k4.symm
    exact ⟨h2.1.congr k5.symm, fun z hz => by rw [← k5 hz]; exact h2.2 z hz⟩
  have hA : ∀ᵐ g ∂J, IsOpen (H \ Sb (Bh K w u q T₀ g)) ∧ ρ '' H ⊆ H \ Sb (Bh K w u q T₀ g) ∧ IsComp (H \ Sb (Bh K w u q T₀ g)) (ρ '' H) := by
    filter_upwards [h1, ho] with g ⟨a1, d, C, k1, k2, _, k4, _⟩ a4
    obtain ⟨X, hX⟩ := a1.occ
    have h2 : IsComp (H \ Sb (Bh K w u q T₀ g)) (rh d u '' H) := bank_comp hu hX k1 k2.fits (sb_off hq a1.tame _)
    rw [k4.image_eq] at h2
    exact ⟨a4, SphereTopology.isComp_subset h2, h2⟩
  have e : E =ᵐ[J] coordField hWin ρ α (chi K) := by
    filter_upwards [h1] with g ⟨a1, d, C, k1, k2, k3, k4, k5, k6⟩
    rw [← k6, coverField_chart hK0 hu k3 k2.lift.1 g]
    exact N42_1Fin.pullAdd_congr k4 (fun z hz => by show -chi K * _ = -chi K * _; rw [k5 hz]) g
  exact bank_mean (F := Bh K w u q T₀) (T := fun g => signedIn (dual K) (T₀ g)) (A := fun g => H \ Sb (Bh K w u q T₀ g)) hρ ha
    (measurable_snd.comp_aemeasurable hF) (N30_2Ker.readSigma_le _) hch hA ⟨hL.1.congr e, (Measure.map_congr e.symm).trans hL.2⟩

/-- The chord of the copy, read with the word at the tip. -/
theorem out_eq (hK : narrow K) {g : HField} (hS : StemGood u (low K w u g) (stm K w u g) l) :
    N47_2FinLaw.out K ((stC K w u i g).word (dual K) 0 0, 0) (fdC K w u i g) = outC K (low K w u g) (cpyN (low K w u g) i) := by
  have hv := stp_valid (i := cpyN (low K w u g) i) hS.slit (N47_2Fin.outerSteps_valid K w) (gap_ne hS.slit.mid)
  show (N47_2Fin.jointGraph ((K, (N47_2Fin.tipSteps (dual K) ((stC K w u i g).word (dual K) 0 0) 0).innerWord K), _)).map exchange = _
  rw [inner_word hK.1 hv]; rfl

/-- **The piece in a cell on a fibre of the banks.** -/
theorem piece_fib (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {q : Curve → Curve} {T₀ : HField → HField} {Mr : Radial → ℝ≥0 → DiskField} {s : ℕ → ℝ≥0}
    (hs : Function.Injective s) (hsd : DenseRange s) {J : Measure HField} {g₁ : HField} (f : Fib K w hu q T₀ Mr s (geometricBanks K w u g₁) J)
    (hN : Nic K w u g₁) (hg₁ : g₁ ∈ Reg K w u) (hS : StemGood u (low K w u g₁) (stm K w u g₁) l) (hU : Unfold u (low K w u g₁) (stm K w u g₁) l Ψ)
    (hc : Rel K ((stC K w u i g₁).word (dual K) 0 0, 0) (wkC K w u i g₁).1 (wkC K w u i g₁).2 n c)
    (hD : c.cham ∈ gaps (wlkV K (low K w u g₁) (cpyN (low K w u g₁) i)))
    (h1 : ∀ᵐ g ∂J, Nic K w u g ∧ g ∈ Reg K w u ∧ vee K w u i g = vee K w u i g₁)
    (hm : ∀ᵐ g ∂J, coordField hWin (roF (low K w u g₁) (cpyN (low K w u g₁) i) c) (alF (low K w u g₁) (cpyN (low K w u g₁) i) c) (chi K) (signedIn (dual K) (T₀ g)) =
      regular hWin (c.v.mean K))
    (hd : ∀ᵐ g ∂J, Drn K ((stC K w u i g₁).word (dual K) 0 0, 0) c (fdC K w u i g)) :
    ∀ᵐ g ∂J, (c.cham.image (outF (low K w u g₁) (cpyN (low K w u g₁) i) Ψ)).piece (fullLift K w u g) =
      (c.cham.piece (outC K (low K w u g) (cpyN (low K w u g) i))).map (outF (low K w u g₁) (cpyN (low K w u g₁) i) Ψ) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hJ := f.prob
  obtain ⟨k1, k2, k3, k4, k5, -, k7⟩ := cell_at hK hu hN hg₁ hc hD hS hU
  set a := low K w u g₁ with ha
  set j := cpyN a i with hj
  set d := celF (K := K) u a j Ψ c with hd'
  obtain ⟨w1, w2, w3⟩ := word_back hK.1 hc.leg hc.fil
  have hfun : d.coverField K u = coordField hWin (rh d u) (ah d u) (chi K) := funext fun g => coverField_chart hK0 hu k3 k2.lift.1 g
  have hoff := f.off k1 k2.fits
  have hL0 := cell_law (F := Bh K w u q T₀) (T := fun g => signedIn (dual K) (T₀ g)) (A := fun g => H \ Sb (Bh K w u q T₀ g)) (rh_conf hu k3) (ah_lift hu k3 k2.lift)
    (N30_2Ker.readSigma_le _) f.ban.2.1 (hoff.mono fun g hg => ⟨hg.1, SphereTopology.isComp_subset hg.2, hg.2⟩) (hm.mono fun g hg => (k7 _).trans hg)
  rw [← hfun] at hL0
  have hL : HasLawOn J (d.coverField K u) ((d.b.innerWord K).field K) := ⟨hL0.1, hL0.2.trans w3.symm⟩
  filter_upwards [cel_piece hK hw hs hsd f k1 k2 hL, N64_2Fin.same_ae hK.1 hc.leg hL0, h1, hd,
    N64_2Fin.joint_ae hK0 hc.leg.1 N47_2FinLaw.meas_half (N3_2.ae_trace hK0 hc.leg.1) hL0] with g b1 b2 ⟨b3, b4, b5⟩ b6 b7
  obtain ⟨c1, c2, -, c4, c5, -⟩ := rec_eq b4 hg₁ b5
  obtain ⟨-, l', Ψ', hS', -⟩ := b3.gd.lift hu b4
  have hgap : gapV a j ≠ 0 := gap_ne hS.slit.mid
  have hfl : d.coverField K u g = c.act K (fdC K w u i g) := by
    have hU' := hU.same c2.symm (SameRecord.index_eq c1).symm
    have h2 := celF_field (K := K) (i := cpyN (low K w u g) i) hS'.slit (gap_ne hS'.slit.mid) rfl (g := g) rfl hU' hc
    rw [celF_same c1 c2, c4] at h2
    exact h2.trans (by show _ = c.act K (ofV (low K w u g) (cpyN (low K w u g) i)); rw [c4])
  have hdr : c.cham.piece (outC K (low K w u g) (cpyN (low K w u g) i)) = (N47_2Fin.jointGraph ((K, c.v), c.act K (fdC K w u i g))).map (c.sp ∘ exchange) := by
    rw [← out_eq hK hS', c5]; exact b6
  have e1 : d.b.innerWord K = (c.v.outerSteps K).innerWord K := rfl
  rw [hfl] at b7
  rw [b1, e1, b2, hfl, hdr]
  -- the two maps
  have hF := outF_strip hgap hU
  have m1 : MapsTo (c.sp ∘ exchange) (closure half) (closure half) := fun x hx => by
    have h2 := N38_1Fin.frontier_strip hc.geom.strip
    have h3 : c.sp (exchange x) ∈ closure c.cham.U := h2.2.1 ▸ mem_image_of_mem _ (N17_2Raw.mapsTo_exchange hx)
    exact closure_mono (N47_2Fin.gap_sub hD).1 h3
  have m2 : ContinuousOn (c.sp ∘ exchange) (closure half) :=
    (N47_2FinLaw.sp_cont c).comp N17_2Rev.continuous_exchange.continuousOn fun x hx => N17_2Raw.mapsTo_exchange hx
  exact (N67_1Fin.map_map' (m2.mono b7) (hF.1.1.2.mono (image_subset_iff.2 fun x hx => m1 (b7 hx)))).symm

end IGBlueprint.Lib.N69_2Fin
