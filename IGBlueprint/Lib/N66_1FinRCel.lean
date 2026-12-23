import IGBlueprint.Lib.N66_1FinRStr
import IGBlueprint.Lib.N66_1FinRStd
import IGBlueprint.Lib.N66_1FinGeo
import IGBlueprint.Lib.N66_1FinCelEnd
import IGBlueprint.Lib.N63_6FinTpj
import IGBlueprint.Lib.N46_3FinRdXRes

/-!
# Node 66.1, `ReadStep`: the half discs of a cell

`cell_clk`: the clock of a side of a cell. `cell_disc`: around a point of a side the chart of the cell over the cover is a half disc along the image of the bank.
`cell_chart`: the chart of the cell is a side chart of the bank. `field_back`: a boundary value in such a half disc is one of the field in the chart of the cell.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Gst wk)
open IGBlueprint.Lib.N47_2FinLaw (cl_iff)
open IGBlueprint.Lib.N62_8Fin

variable {Z : BankPair} {X : Curve} {C : Chamber} {d : RoundCell} {u : ℂ} {s : Side} {x : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℝ → ℝ}

/-- The clock of a side of a cell. -/
structure Clk (Z : BankPair) (d : RoundCell) (s : Side) (φ : ℝ → ℝ) : Prop where
  cont : ContinuousOn φ (Ioi 0)
  mono : StrictMonoOn φ (Ioi 0)
  mem : ∀ v > 0, φ v ∈ Ioo (0 : ℝ) 1
  run : ∀ v > 0, (Z s).run (φ v) = d.f (realPt (s.sign * v))

theorem cell_clk (G : Gst Z X C d.f) (s : Side) : ∃ φ, Clk Z d s φ := by
  obtain ⟨φ, l, e, h1, h2, h3, h4, -, h5, h6, h7, h8⟩ := G.clock s
  have hφ : ∀ v > 0, φ v ∈ Ioo (0 : ℝ) 1 := fun v hv =>
    ⟨(h4 ▸ h1 : 0 ≤ φ 0).trans_lt (h6 self_mem_Ici (show (0:ℝ) ≤ v from le_of_lt hv) hv), (h7 v (show (0:ℝ) ≤ v from le_of_lt hv)).2.trans_le h3⟩
  refine ⟨φ, h5.mono Ioi_subset_Ici_self, h6.mono Ioi_subset_Ici_self, hφ, fun v hv => ?_⟩
  rw [← G.pt_wk s (Ioo_subset_Ico_self (hφ v hv)), h8 v (show (0:ℝ) ≤ v from le_of_lt hv), G.val (cl_iff.2 (by simp))]; rfl

theorem ray_abs (hx : x ∈ s.ray) : s.sign * x = |x| := by
  have hx' : 0 < s.sign * x := hx
  cases s <;> simp only [Side.sign] at hx' ⊢
  · rw [abs_of_neg (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

theorem ray_add (hx : x ∈ s.ray) {y : ℝ} (hy : y ∈ Ioo (-|x|) |x|) : 0 < s.sign * (x + y) := by
  have h1 := ray_abs hx
  have h2 := hy.1; have h3 := hy.2
  cases s <;> simp only [Side.sign] at h1 ⊢ <;> linarith

theorem base_cl {r : ℝ} {z : ℂ} (hz : z ∈ base r) : (x : ℂ) + z ∈ closure H := cl_iff.2 (by simpa using hz.1)

theorem half_up {r : ℝ} {z : ℂ} (hz : z ∈ halfDisk r) : (x : ℂ) + z ∈ H := by
  show (0 : ℝ) < ((x : ℂ) + z).im
  have : 0 < z.im := hz.1
  simpa using this

/-- The time of the point `x + y` on the side `s`. -/
def tm (φ : ℝ → ℝ) (s : Side) (x y : ℝ) : ℝ := φ (s.sign * (x + y))

theorem Clk.run' (K : Clk Z d s φ) (hx : x ∈ s.ray) {y : ℝ} (hy : y ∈ Ioo (-|x|) |x|) : (Z s).run (tm φ s x y) = d.f (pt ((x : ℂ) + (y : ℂ))) := by
  have h1 := K.run _ (ray_add hx hy)
  unfold tm
  rw [h1, ← mul_assoc, show s.sign * s.sign = 1 by cases s <;> simp [Side.sign], one_mul, ← Complex.ofReal_add]; rfl

theorem Clk.tmc (K : Clk Z d s φ) (hx : x ∈ s.ray) : ContinuousOn (tm φ s x) (Ioo (-|x|) |x|) :=
  K.cont.comp (f := fun y : ℝ => s.sign * (x + y)) (by fun_prop) fun _ hy => ray_add hx hy

theorem Clk.tmm (K : Clk Z d s φ) (hx : x ∈ s.ray) : StrictMonoOn (fun y => s.sign * tm φ s x y) (Ioo (-|x|) |x|) := fun y hy y' hy' h => by
  have h1 := ray_add hx hy; have h2 := ray_add hx hy'
  show s.sign * φ _ < s.sign * φ _
  cases s with
  | left =>
    have := K.mono h2 h1 (by simp only [Side.sign]; linarith)
    simp only [Side.sign] at this ⊢; linarith
  | right =>
    have := K.mono h1 h2 (by simp only [Side.sign]; linarith)
    simp only [Side.sign] at this ⊢; linarith

/-- **The half disc of a cell along the image of the bank.** -/
theorem cell_disc (hu : u ∈ H) (hZ : Z.occupiedAt u X) (hC : C ∈ Z.disks) (G : Gst Z X C d.f) (hL : Lift H (localCoord ((d.projected u).chart u)) (d.projected u).arg)
    (hne : ∀ t ∈ Ioo (0 : ℝ) 1, coverOut u ((Z s).run t) ≠ pole) (K : Clk Z d s φ) (hx : x ∈ s.ray) :
    Disc (img u (Z s)) (φ |x|) (fun z => gc d u (x + z)) (fun z => (d.projected u).arg (x + z)) |x| s (tm φ s x) := by
  have hx0 : 0 < |x| := by rw [← ray_abs hx]; exact hx
  have hcf := gc_conf hu hZ hC G.fit
  have hsh : DifferentiableOn ℂ (fun z : ℂ => (x : ℂ) + z) (halfDisk |x|) := by fun_prop
  have hreal : ∀ z ∈ base |x|, z.im = 0 → z = (z.re : ℂ) ∧ z.re ∈ Ioo (-|x|) |x| := fun z hz h => by
    have h1 : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    refine ⟨h1, abs_lt.1 ?_⟩
    have := hz.2
    rwa [h1, Complex.norm_real, Real.norm_eq_abs] at this
  have hrs : ∀ y ∈ Ioo (-|x|) |x|, gc d u ((x : ℂ) + (y : ℝ)) = img u (Z s) (tm φ s x y) := fun y hy => by
    show value (coverOut u (d.f (pt _))) = value (coverOut u ((Z s).run _))
    rw [K.run' hx hy]
  refine ⟨hx0, fun z hz => ?_, hcf.hol.comp hsh fun z hz => half_up hz, fun z hz w hw e => add_left_cancel (hcf.inj (half_up hz) (half_up hw) e),
    fun z hz => hcf.maps (half_up hz), ⟨hL.1.comp hsh.continuousOn fun z hz => half_up hz, fun z hz => ?_⟩, K.tmc hx, K.tmm hx, ?_, fun y hy => hrs y hy, fun z hz t ht e => ?_⟩
  · -- the continuity
    have hin : ∀ w ∈ base |x|, d.f (pt ((x : ℂ) + w)) ∈ Z.closed := fun w hw => by
      rcases hw.1.eq_or_lt with h | h
      · obtain ⟨h1, h2⟩ := hreal w hw h.symm
        rw [h1, ← K.run' hx h2]
        have h3 := Ioo_subset_Icc_self (K.mem _ (ray_add hx h2))
        refine rim_closed Z ?_
        cases s
        · exact Or.inl ⟨_, h3, rfl⟩
        · exact Or.inr ⟨_, h3, rfl⟩
      · exact Or.inl (disk_occ hC (G.memU (half_up ⟨h, by rw [mem_ball_zero_iff]; exact hw.2⟩)))
    have hfc : ContinuousOn (fun w : ℂ => d.f (pt ((x : ℂ) + w))) (base |x|) := by
      refine G.fit.1.1.1.2.comp (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun w : ℂ => (x : ℂ) + w)).continuousOn fun w hw => ?_
      exact N57_2Fin.clH_half (base_cl hw)
    have hcc : ContinuousOn (coverOut u) Z.closed := (out_cont hu).comp_continuousOn hZ.2.1
    have hnp : coverOut u (d.f (pt ((x : ℂ) + z))) ≠ pole := by
      rcases hz.1.eq_or_lt with h | h
      · obtain ⟨h1, h2⟩ := hreal z hz h.symm
        rw [h1, ← K.run' hx h2]; exact hne _ (K.mem _ (ray_add hx h2))
      · rw [(gc_pt hu hZ hC G.fit (half_up ⟨h, by rw [mem_ball_zero_iff]; exact hz.2⟩)).1]
        exact OnePoint.coe_ne_infty _
    exact (N59_2Fin.continuousAt_value' hnp).comp_continuousWithinAt (f := fun w : ℂ => coverOut u (d.f (pt ((x : ℂ) + w)))) ((hcc.comp hfc hin) z hz)
  · have h1 := hL.2 _ (half_up (x := x) hz)
    have h2 : deriv (fun z => gc d u (x + z)) z = deriv (gc d u) (x + z) := deriv_comp_const_add (gc d u) (x : ℂ) z
    rw [h2]; exact h1
  · show φ (s.sign * (x + 0)) = _
    rw [add_zero, ray_abs hx]
  · -- the half disc is off the bank
    have h1 := hcf.maps (half_up (x := x) hz)
    have hp : coverOut u ((Z s).run t) ≠ pole := fun h => by
      have h2 : 0 < (gc d u (x + z)).im := h1
      rw [show gc d u (x + z) = value (coverOut u ((Z s).run t)) from e, h] at h2
      exact absurd h2 (by simp [value, pole])
    obtain ⟨z₀, -, hz₀⟩ := cel_comp hu hZ hC G.fit
    have h2 : gc d u (x + z) ∈ H \ trc u Z := by
      have h3 : gc d u (x + z) ∈ cel d u := ⟨_, half_up hz, rfl⟩
      rw [hz₀] at h3; exact connectedComponentIn_subset _ _ h3
    refine h2.2 ⟨(Z s).run t, ?_, ?_⟩
    · cases s
      · exact Or.inl ⟨t, ht, rfl⟩
      · exact Or.inr ⟨t, ht, rfl⟩
    · have h3 : gc d u (x + z) = value (coverOut u ((Z s).run t)) := e
      rw [h3, N57_2Fin.pt_value hp]

/-- **The chart of a cell is a side chart of the bank.** -/
theorem cell_chart (G : Gst Z X C d.f) (hT : PairLift (closure H) (localCoord d.f) d.turn) (K : Clk Z d s φ) (hx : x ∈ s.ray) (o : ℝ) :
    SideChart (reoff (cp (Z s) a) o) s.opp (φ |x|) |x| (fun z => localCoord d.f (x + z)) (fun z w => d.turn (x + z) (x + w)) (fun z => d.arg (x + z)) (tm φ s x) ∧
      MapsTo (fun z : ℂ => localCoord d.f (x + z)) (halfDisk |x|) H := by
  have hx0 : 0 < |x| := by rw [← ray_abs hx]; exact hx
  have hadd : ∀ z : ℂ, Tendsto (fun w : ℂ => (x : ℂ) + w) (𝓝[≠] z) (𝓝[≠] ((x : ℂ) + z)) := fun z =>
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto z).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with w hw using fun e => hw (add_left_cancel e)⟩
  refine ⟨⟨hx0, G.cont.comp (by fun_prop) fun z hz => base_cl hz, fun z hz w hw e => add_left_cancel (G.inj (base_cl hz) (base_cl hw) e),
    G.diff.comp (by fun_prop) fun z hz => half_up hz, ⟨?_, fun z hz w hw hzw => ?_⟩, fun z hz => ?_, ?_, K.tmc hx, ?_, fun y hy => ⟨K.mem _ (ray_add hx hy), ?_⟩⟩,
    fun z hz => G.mapsH (half_up hz)⟩
  · exact hT.1.comp (f := fun p : ℂ × ℂ => ((x : ℂ) + p.1, (x : ℂ) + p.2)) (by fun_prop) fun p hp =>
      ⟨base_cl hp.1, base_cl hp.2.1, fun e => hp.2.2 (add_left_cancel e)⟩
  · have h1 := hT.2 _ (base_cl (x := x) hz) _ (base_cl (x := x) hw) fun e => hzw (add_left_cancel e)
    rwa [add_sub_add_left_eq_sub] at h1
  · exact ((N57_2Fin.turn_arg (F := localCoord d.f) G.diff (G.inj.mono subset_closure) (N27_3Fin.pairLift_mono hT subset_closure)).2 _ (half_up hz)).comp (hadd z)
  · show φ (s.sign * (x + 0)) = _
    rw [add_zero, ray_abs hx]
  · rw [show s.opp.opp = s by cases s <;> rfl]; exact K.tmm hx
  · show value (d.f (pt ((x : ℂ) + (y : ℝ)))) = value ((Z s).run (tm φ s x y))
    rw [K.run' hx hy]

/-- **A boundary value in a half disc of a cell** is one of the field in the chart of the cell. -/
theorem field_back {f : ℂ → ℂ} {α : ℂ → ℝ} {χ r v : ℝ} {ω : HField} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hm : MapsTo f H H) (hα : ContinuousOn α H)
    (h : boundaryValue (coordField (hCap r) (fun z => f (x + z)) (fun z => α (x + z)) χ ω) (Ioo (-r) r) v) :
    boundaryValue (coordField hWin f α χ ω) (Ioo (x - r) (x + r)) v := by
  have h0 : MapsTo (fun z : ℂ => z + (x : ℂ)) H H := fun z hz => by
    show (0 : ℝ) < (z + (x : ℂ)).im
    have : 0 < z.im := hz
    simpa using this
  have hle : hCap r ≤ hWin := fun z hz => by
    have : z ∈ points (hCap r) := hz
    rw [cap_pts] at this; exact this.1
  -- the translated field
  have e1 : moveField hWin (x : ℂ) 0 (coordField hWin f α χ ω) = coordField hWin (fun z => f (x + z)) (fun z => α (x + z)) χ ω := by
    have h1 : moveField hWin (x : ℂ) 0 (coordField hWin f α χ ω) = coordField hWin (fun z => z + (x : ℂ)) (fun _ => 0) χ (coordField hWin f α χ ω) := by
      unfold moveField coordField; congr 1; funext z; simp
    rw [h1]
    exact N14_1.coordField_comp_on χ hd hi hm hα (by fun_prop) (fun z _ w _ e => add_right_cancel e) h0 continuousOn_const
      (fun z _ => by simp only [Function.comp_apply]; rw [add_comm]) (fun z _ => by simp only [add_zero]; rw [add_comm]) ω
  have hsh : MapsTo (fun z : ℂ => (x : ℂ) + z) H H := fun z hz => by have := h0 hz; simpa only [add_comm] using this
  have h2 : boundaryValue (moveField hWin (x : ℂ) 0 (coordField hWin f α χ ω)) (Ioo (-r) r) v := by
    rw [e1]
    refine N46_3Fin.RdX.bv_up hle ?_
    have e2 : restrictField (hCap r) (coordField hWin (fun z => f (x + z)) (fun z => α (x + z)) χ ω) = coordField (hCap r) (fun z => f (x + z)) (fun z => α (x + z)) χ ω :=
      N21_2.restrictField_pullAdd (U := hWin) hle (hd.comp (by fun_prop) hsh) (fun z hz w hw e => add_left_cancel (hi (hsh hz) (hsh hw) e)) (hm.comp hsh)
        (continuousOn_const.mul (hα.comp (by fun_prop) hsh)) ω
    rw [e2]; exact h
  have h3 := N63_6Fin.bv_move (P := -x) (I := Ioo (-r) r) (J := Ioo (x - r) (x + r)) (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) h2
  have e3 : moveField hWin ((-x : ℝ) : ℂ) 0 (moveField hWin (x : ℂ) 0 (coordField hWin f α χ ω)) = coordField hWin f α χ ω := by
    set g := coordField hWin f α χ ω
    have h4 : MapsTo (fun z : ℂ => z + ((-x : ℝ) : ℂ)) H H := fun z hz => by
      show (0 : ℝ) < (z + ((-x : ℝ) : ℂ)).im
      have : 0 < z.im := hz
      simpa using this
    have a1 : ∀ (y : ℝ) (g : HField), moveField hWin (y : ℂ) 0 g = coordField hWin (fun z => z + (y : ℂ)) (fun _ => 0) 1 g := fun y g => by
      unfold moveField coordField; congr 1; funext z; simp
    rw [a1, a1, N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hWin) (j := id) (c := fun _ => 0) 1 (by fun_prop) (fun z _ w _ e => add_right_cancel e) h0
      continuousOn_const (by fun_prop) (fun z _ w _ e => add_right_cancel e) h4 continuousOn_const (fun z _ => by simp) (fun z _ => by simp), plate_field]
  rwa [e3] at h3

end IGBlueprint.Lib.N66_1Fin
