import IGBlueprint.Lib.N53_4FinChn
import IGBlueprint.Lib.N46_2FinRcB
import IGBlueprint.Lib.N46_3FinRed

/-!
# Node 53.4: two fields with the same record

`At`: a good field at a visit. `Tw`: the filling is the same up to the visit. `tw_of`: this is read from the length and the path of the record.
`Tw.past`, `Tw.dom`, `Tw.reg`, `Tw.outer`: the earlier visits, the domains, and the fields outside are the same.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (ar ar_strict ar_zero ar_cont sTime_eq sPath_at past_sPath cut_sTime outer out pinTest pinIx pinInt)

/-! ### The pins -/

/-- **The change of the pin is read from the field outside.** -/
theorem idx_diff {r : ℝ} (hr : 0 < r) (g : WPField r) {U W : Window} (hW : N46_2Fin.Site W) (hle : U ≤ W) :
    exteriorIndex g (out W) - exteriorIndex g (out U) = -⌊(outer g (out U)).read (pinTest (pinIx (out W))) / r⌋ := by
  rw [show (outer g (out U)).read (pinTest (pinIx (out W))) = _ from N46_2Fin.read_res _ ((N46_2Fin.pin_supp hW).trans (N46_2Fin.out_mono hle))]
  show _ = pinInt r (pinIx (out W)) (shift g.rep (exteriorIndex g (out U) * r))
  rw [N46_2Fin.pinInt_shift hr (N46_2Fin.good_pin hW).1, ← N46_2Fin.index_eq hr hW]

/-- The outside at a larger domain. -/
theorem out_read {r : ℝ} (g : WPField r) {U W : Window} (hle : U ≤ W) : outer g (out W) = ⟨out W,
    shift (restrictField (out W) (outer g (out U)).h) ((exteriorIndex g (out W) - exteriorIndex g (out U) : ℤ) * r)⟩ := by
  show (⟨out W, restrictField _ (shift g.rep (exteriorIndex g (out W) * r))⟩ : Patch) = _
  congr 1
  have e : shift g.rep (exteriorIndex g (out W) * r) =
      shift (shift g.rep (exteriorIndex g (out U) * r)) ((exteriorIndex g (out W) - exteriorIndex g (out U) : ℤ) * r) := by
    rw [N25_2Pin.shift_shift]; congr 1; push_cast; ring
  rw [e, N29_12Fin.restrict_shift le_top]
  congr 1
  exact (N28_2Fin.restrict_restrict (N46_2Fin.out_mono hle) le_top _).symm

/-- The field outside a larger domain from the field outside. -/
theorem out_same {r : ℝ} (hr : 0 < r) {g g' : WPField r} {U U' W : Window} (hW : N46_2Fin.Site W) (h1 : U ≤ W) (h2 : U' ≤ W)
    (h : outer g (out U) = outer g' (out U')) : outer g (out W) = outer g' (out W) := by
  rw [out_read g h1, out_read g' h2, idx_diff hr g hW h1, idx_diff hr g' hW h2, h]

/-! ### Two fields -/

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {h h' : WPField p.r} {i j : ℕ}

/-- The domain at a visit. -/
abbrev Dm (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i : ℕ) (h : WPField p.r) : Window := (lowVisits K G p z).target h i

/-- The field outside in the record. -/
theorem rec_out (i : ℕ) (h : WPField p.r) : (record' (lowVisits K G p z) i h).2.2.2 = outer h (out (Dm K G p z i h)) := rfl

/-- The good fields at a visit. -/
structure At (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i : ℕ) (h : WPField p.r) : Prop where
  fil : Fil K G p z h
  act : h ∈ (lowVisits K G p z).visited i

/-- The filling is the same up to the visit. -/
structure Tw (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i : ℕ) (h h' : WPField p.r) : Prop where
  time : tm K G p z i h' = tm K G p z i h
  eta : ∀ t ≤ tm K G p z i h, eta K G p z h' t = eta K G p z h t

namespace At
variable (A : At K G p z i h)
include A

theorem tI : (lowVisits K G p z).time h i ∈ unitInterval := Ioo_subset_Icc_self (A.fil.fld.time_in A.fil.lab A.act).1

/-- The length in the record. -/
theorem len : (record' (lowVisits K G p z) i h).1 = Real.exp (tm K G p z i h) := by
  have h1 := A.fil.fld.time_in A.fil.lab A.act
  rw [A.fil.visit.2 A.act, exp_ell A.fil.fld.fill (Ioo_subset_Ioc_self h1.1), sTime_eq _ A.tI]
  show (Curve.part _ 0 _).sTime 1 = _
  rw [cut_sTime A.tI ⟨zero_le_one, le_rfl⟩, mul_one]

/-- The path in the record. -/
theorem path (x : ℝ) : (record' (lowVisits K G p z) i h).2.1 x = (Yp K G p z h).sPath (min x (Real.exp (tm K G p z i h))) := by
  have h1 := A.fil.fld.time_in A.fil.lab A.act
  rw [A.fil.visit.2 A.act, exp_ell A.fil.fld.fill (Ioo_subset_Ioc_self h1.1), sTime_eq _ A.tI]
  exact past_sPath A.fil.fld.fill A.tI x

theorem path_cont : Continuous (record' (lowVisits K G p z) i h).2.1 := by
  rw [show (record' (lowVisits K G p z) i h).2.1 = _ from funext A.path]
  exact A.fil.area.2.2.1.comp (continuous_id.min continuous_const)

/-- The filling from the path in the record. -/
theorem eta_path {t : ℝ} (ht : t ≤ tm K G p z i h) : eta K G p z h t = value ((record' (lowVisits K G p z) i h).2.1 (Real.exp t)) := by
  rw [A.path, min_eq_left (Real.exp_le_exp.2 ht)]; rfl

/-- The domain is the component of the origin. -/
theorem dom_eq : Dm K G p z i h = win (connectedComponentIn (N53_4Fin.eta K G p z h '' Iic (tm K G p z i h))ᶜ 0) := by
  refine (A.fil.target A.act).symm.trans ?_
  rw [A.fil.reg_clk (A.fil.tm_lt A.act)]

theorem dom_pts : points (Dm K G p z i h) = connectedComponentIn (N53_4Fin.eta K G p z h '' Iic (tm K G p z i h))ᶜ 0 := by
  refine (congrArg points (A.fil.target A.act).symm).trans ?_
  rw [N45_1Fin.points_region A.fil.geo.valid, A.fil.reg_clk (A.fil.tm_lt A.act)]

/-- **There are points outside.** -/
theorem site : N46_2Fin.Site (Dm K G p z i h) := by
  have h1 := (A.fil.fld.time_in A.fil.lab A.act).1
  have h2 := A.fil.fld.fill.2.2.2.2.2.2.2 0 _ le_rfl h1.1 h1.2.le
  refine h2.mono fun w hw => ?_
  show w ∈ interior _
  refine interior_mono (fun x hx hd => ?_) hw
  rw [A.dom_pts] at hd
  refine connectedComponentIn_subset _ _ hd ?_
  rw [A.fil.visit.2 A.act]
  exact (A.fil.fld.flow.past A.fil.fld.fill h1 x).1 hx

theorem dom_le (B : At K G p z j h) (hij : tm K G p z j h ≤ tm K G p z i h) : Dm K G p z i h ≤ Dm K G p z j h := by
  show points _ ⊆ points _
  rw [A.dom_pts, B.dom_pts]
  exact connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 hij)))

end At

/-- **The path at rational times and the length are enough.** -/
theorem tw_of (A : At K G p z i h) (B : At K G p z i h') (e1 : (record' (lowVisits K G p z) i h).1 = (record' (lowVisits K G p z) i h').1)
    (e2 : ∀ q : ℚ, (record' (lowVisits K G p z) i h).2.1 q = (record' (lowVisits K G p z) i h').2.1 q) : Tw K G p z i h h' := by
  have e3 := (Rat.denseRange_cast (𝕜 := ℝ)).equalizer A.path_cont B.path_cont (funext e2)
  rw [A.len, B.len, Real.exp_eq_exp] at e1
  exact ⟨e1.symm, fun t ht => by rw [A.eta_path ht, B.eta_path (e1 ▸ ht), e3]⟩

namespace Tw
variable (T : Tw K G p z i h h')
include T

theorem symm : Tw K G p z i h' h := ⟨T.time.symm, fun t ht => (T.eta t (T.time ▸ ht)).symm⟩

theorem img {t : ℝ} (ht : t ≤ tm K G p z i h) : N53_4Fin.eta K G p z h' '' Iic t = N53_4Fin.eta K G p z h '' Iic t :=
  image_congr fun s hs => T.eta s ((mem_Iic.1 hs).trans ht)

theorem clk {t : ℝ} (ht : t ≤ tm K G p z i h) : N53_4Fin.clk K G p z h' t = N53_4Fin.clk K G p z h t := by
  unfold N53_4Fin.clk; rw [T.img ht]

theorem past_sub (A : At K G p z i h) (B : At K G p z i h') (C : h ∈ (lowVisits K G p z).visited j) (hj : tm K G p z j h ≤ tm K G p z i h) :
    h' ∈ (lowVisits K G p z).visited j ∧ tm K G p z j h' ≤ tm K G p z j h := by
  have h1 : tm K G p z j h < ell (Yp K G p z h') 1 := by
    refine hj.trans_lt ?_
    rw [← T.time]; exact B.fil.tm_lt B.act
  obtain ⟨u, hu, e⟩ := ell_onto B.fil.fld.fill h1
  have h2 : (Yp K G p z h').run u = pt (z j) := by
    rw [← B.fil.fld.flow.pth_ell B.fil.fld.fill hu, e]
    exact congrArg pt ((T.eta _ hj).trans (A.fil.eta_tm C))
  have h3 : h' ∈ (lowVisits K G p z).visited j := ⟨u, Ioo_subset_Icc_self hu, h2⟩
  refine ⟨h3, ?_⟩
  rw [B.fil.visit.2 h3]
  exact (B.fil.least h3).2 ⟨h1, (T.eta _ hj).trans (A.fil.eta_tm C)⟩

/-- **The earlier visits are the same.** -/
theorem past (A : At K G p z i h) (B : At K G p z i h') : ((h ∈ (lowVisits K G p z).visited j ∧ tm K G p z j h ≤ tm K G p z i h) ↔
    h' ∈ (lowVisits K G p z).visited j ∧ tm K G p z j h' ≤ tm K G p z i h') ∧
    (h ∈ (lowVisits K G p z).visited j → tm K G p z j h ≤ tm K G p z i h → tm K G p z j h' = tm K G p z j h) := by
  have k1 : ∀ (h1 : h ∈ (lowVisits K G p z).visited j) (h2 : tm K G p z j h ≤ tm K G p z i h), tm K G p z j h' = tm K G p z j h := fun h1 h2 => by
    obtain ⟨a1, a2⟩ := T.past_sub A B h1 h2
    exact le_antisymm a2 (T.symm.past_sub B A a1 (a2.trans (h2.trans T.time.ge))).2
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨(T.past_sub A B h1 h2).1, by rw [k1 h1 h2, T.time]; exact h2⟩, fun ⟨h1, h2⟩ => ?_⟩, k1⟩
  obtain ⟨a1, a2⟩ := T.symm.past_sub B A h1 h2
  exact ⟨a1, a2.trans (h2.trans T.time.le)⟩

/-- The domains at the earlier visits are the same. -/
theorem dom (A : At K G p z i h) (B : At K G p z i h') (C : h ∈ (lowVisits K G p z).visited j) (hj : tm K G p z j h ≤ tm K G p z i h) :
    Dm K G p z j h' = Dm K G p z j h := by
  have h1 := (T.past A B).2 C hj
  have h2 := (T.past_sub A B C hj).1
  rw [(At.mk B.fil h2).dom_eq, (At.mk A.fil C).dom_eq, h1, T.img hj]

/-- **The field outside at the earlier visits is the same.** -/
theorem outer (hr : 0 < p.r) (A : At K G p z i h) (B : At K G p z i h')
    (ho : (record' (lowVisits K G p z) i h).2.2.2 = (record' (lowVisits K G p z) i h').2.2.2)
    (C : h ∈ (lowVisits K G p z).visited j) (hj : tm K G p z j h ≤ tm K G p z i h) :
    (record' (lowVisits K G p z) j h').2.2.2 = (record' (lowVisits K G p z) j h).2.2.2 := by
  have h2 := (T.past A B).1.1 ⟨C, hj⟩
  have h3 := T.dom A B C hj
  have h4 : Dm K G p z i h' ≤ Dm K G p z j h := by
    have h9 := B.dom_le ⟨B.fil, h2.1⟩ h2.2
    rw [h3] at h9; exact h9
  rw [rec_out, rec_out] at ho
  rw [rec_out, rec_out]
  have h7 : N46_2Fin.Site (Dm K G p z j h) := (At.mk A.fil C).site
  have h8 : Dm K G p z i h ≤ Dm K G p z j h := A.dom_le ⟨A.fil, C⟩ hj
  generalize Dm K G p z j h' = W' at h3 ⊢
  subst h3
  have h5 := out_same hr h7 h8 h4 ho
  exact h5.symm

/-- The regions up to the visit are the same. -/
theorem reg (A : At K G p z i h) (B : At K G p z i h') {s : ℝ} (hs : s ≤ N53_4Fin.clk K G p z h (tm K G p z i h)) :
    (chn K G p z h').U s = (chn K G p z h).U s := by
  have hlt := A.fil.tm_lt A.act
  obtain ⟨t, ht, e⟩ : ∃ t ≤ tm K G p z i h, N53_4Fin.clk K G p z h t = s := by
    obtain ⟨t, ht, e⟩ : s ∈ N53_4Fin.clk K G p z h '' Iio (ell (Yp K G p z h) 1) := by rw [A.fil.clk_image]; exact mem_univ _
    rcases le_total t (tm K G p z i h) with h1 | h1
    · exact ⟨t, h1, e⟩
    · exact ⟨_, le_rfl, le_antisymm (e ▸ A.fil.clk_mono hlt ht h1) hs⟩
  have hlt' : t < ell (Yp K G p z h') 1 := by
    refine ht.trans_lt ?_
    rw [← T.time]; exact B.fil.tm_lt B.act
  show win _ = win _
  rw [← e, A.fil.reg_clk (ht.trans_lt hlt)]
  conv_lhs => rw [← T.clk ht]
  rw [B.fil.reg_clk hlt', T.img ht]

end Tw

end IGBlueprint.Lib.N53_4Fin
