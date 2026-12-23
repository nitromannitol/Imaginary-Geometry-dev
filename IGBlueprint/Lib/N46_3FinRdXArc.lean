import IGBlueprint.Lib.N46_3FinRdXShr
import IGBlueprint.Lib.N46_3FinRdXMrk
import IGBlueprint.Lib.N46_3FinRdXJor
import IGBlueprint.Lib.N46_3FinRdXCrl

/-!
# Node 46.3, `ReadStep`: the heights on the two arcs at a visit

At a visit the boundary values of the logarithmic chart run along the first arm between the marks `v` and `w`, and along the second arm between `w` and
`v + 2 pi`. **`arcs_of`**: the driver is strictly between the two copies of the separator, and the field has on the two arcs the two constant heights.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_3Fin
open IGBlueprint.Lib.N45_1Fin (Chart chart lift impression_eq points_region cis_eq)
open IGBlueprint.Lib.N53_2Fin (Om lift_mem)
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt)
open IGBlueprint.Lib.N53_3Fin.Ch (thE Fn)

variable {A B : Passage} {l : Lens} {c : Curve} {d : InwardLift} {θ : ℝ → ℝ} {w v : ℝ → ℝ} {a b : OffRay} {O : Set ℂ} {u : ℂ} {s : ℝ}
  {p : Seed} {T : PlaneField} {α β : ℝ → ℝ → ℝ}

/-- What the past occupies is not in the domain of zero. -/
theorem past_off (V : Lft A B l c d θ) (P : Fpt A B d (d.phys s) u a b O) {z : ℂ} (hz : z ∈ closure O) : z ∉ Om (win (d.regionAt s)) := fun h => by
  have h1 : Complex.exp z ∈ d.regionAt s := by rw [← points_region V.run.valid s]; exact h
  rw [P.cl] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have h2 := connectedComponentIn_subset _ _ h1
  exact h2 ⟨r, hr, (V.run.exp r).symm⟩

/-- **The boundary of the domain between the marks is the boundary of the past.** -/
theorem on_front (V : Lft A B l c d θ) (hc : d.clock) (P : Fpt A B d (d.phys s) u a b O) {x : ℝ} (hp : d.f s (cpt x) ≠ pole)
    (h : d.impression s x ∈ d.L '' Iic (d.phys s)) : d.impression s x ∈ frontier O := by
  rw [← P.cl] at h
  rw [P.pas.opn.frontier_eq]
  refine ⟨h, fun hx => ?_⟩
  obtain ⟨-, -, h1, -⟩ := bd_past V hc s x hp
  have h2 : IsOpen (Complex.exp '' O) := (Complex.isOpenMap_exp) _ P.pas.opn
  obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := mem_closure_iff.1 h1 _ h2 ⟨_, hx, rfl⟩
  exact past_off V P (subset_closure hz) (show Complex.exp z ∈ points (win (d.regionAt s)) by rw [points_region V.run.valid s]; exact hy)

/-- **The two arcs.** -/
theorem arcs_of (V : Lft A B l c d θ) (hO : Oc B.pos (deck 1 ∘ A.pos)) (hw : d.drives w) (hv : d.separator w v)
    (P : Fpt A B d (d.phys s) u a b O) (a1 : Ari a u) (a2 : Ari b u) (M : Ams p T a b O α β) (hJ : JordanDisk (onSphere (win (d.regionAt s))))
    (h1 : ∀ r ≤ d.phys s, d.X r = d.X (d.phys s) → r = d.phys s) :
    w s ∈ Ioo (v s) (v s + fullTurn) ∧
    (∀ x ∈ Ioo (v s) (w s), RdAt T (Complex.exp ∘ lift (d.f s) s) (Et p (thE (d.f s) s) (lift (d.f s) s)) x (lam p.q - π / 2 * p.σ - 2 * π * p.σ)) ∧
    ∀ x ∈ Ioo (w s) (v s + fullTurn),
      RdAt T (Complex.exp ∘ lift (d.f s) s) (Et p (thE (d.f s) s) (lift (d.f s) s)) x (-lam p.q - 3 * π / 2 * p.σ) := by
  have hc := hw.1
  have hd : d.valid := V.run.valid
  have hC : Chart (win (d.regionAt s)) s (d.f s) := chart hc s
  obtain ⟨hvw, hin⟩ := in_copy V hO hw hv s
  obtain ⟨hfw, hiw, -, -⟩ := hw.2.2 s
  have hu : d.impression s (w s) = u := hiw.trans P.at_
  have hft := ft_pos
  have hX0 : ∀ r, d.X r ≠ 0 := fun r => (hd.2.2.2.2.1 r).2
  have hcl : IsClosed (d.L '' Iic (d.phys s)) := by rw [← P.cl]; exact isClosed_closure
  have hfn : d.f s (cpt (w s)) ≠ pole := by rw [hfw]; exact OnePoint.coe_ne_infty _
  -- a point over the tip in the past is the tip
  have htip : ∀ n : ℤ, deck n u ∈ d.L '' Iic (d.phys s) → n = 0 := fun n ⟨r, hr, e⟩ => by
    have e1 : d.X r = d.X (d.phys s) := by
      rw [← V.run.exp r, ← V.run.exp (d.phys s), e, P.at_, deck_exp]
    rw [h1 r hr e1, P.at_] at e
    have := congrArg Complex.im e
    simp [deck] at this
    rcases this with h | h
    · exact absurd h hft.ne'
    · exact h
  -- the mark at a translate of the driver
  have hturn : ∀ (n : ℤ), cpt (w s + n * fullTurn) = cpt (w s) ∧ d.impression s (w s + n * fullTurn) = deck n u := fun n => by
    have e1 : cis (w s + n * fullTurn) = cis (w s) := by
      unfold cis
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
      unfold fullTurn; push_cast; ring
    refine ⟨by unfold cpt; rw [e1], ?_⟩
    rw [← hu]
    unfold InwardLift.impression deck
    dsimp only
    rw [e1]; push_cast; ring
  have hlim : ∀ (n : ℤ), w s + n * fullTurn ∈ closure (Ioo (v s) (v s + fullTurn)) → n = 0 := fun n hn => by
    refine htip n ?_
    obtain ⟨e1, e2⟩ := hturn n
    have h2 : ContinuousOn (d.impression s) (insert (w s + n * fullTurn) (Ioo (v s) (v s + fullTurn))) := imp_contOn hc fun x hx => by
      rcases hx with rfl | hx
      · rw [e1]; exact hfn
      · exact (hin x hx).1
    have h3 := ((h2 _ (mem_insert _ _)).mono (subset_insert _ _)).mem_closure hn (fun x hx => (hin x hx).2)
    rwa [hcl.closure_eq, e2] at h3
  have hclI : closure (Ioo (v s) (v s + fullTurn)) = Icc (v s) (v s + fullTurn) := closure_Ioo (by linarith)
  have hwJ : w s ∈ Ioo (v s) (v s + fullTurn) := by
    refine ⟨lt_of_le_of_ne (by linarith [hvw.1]) fun e => ?_, lt_of_le_of_ne (by linarith [hvw.2]) fun e => ?_⟩
    · have := hlim 1 (by rw [hclI, ← e]; constructor <;> push_cast <;> linarith)
      omega
    · have := hlim (-1) (by rw [hclI, e]; constructor <;> push_cast <;> linarith)
      omega
  -- the path
  set E : ℝ → ℂ := d.impression s with hE
  have hEl : ∀ x : ℝ, lift (d.f s) s (x : ℂ) = E x := fun x => (impression_eq d s x).symm
  have hEc : ContinuousOn E (Ioo (v s) (v s + fullTurn)) := imp_contOn hc fun x hx => (hin x hx).1
  have hEF : ∀ x ∈ Ioo (v s) (v s + fullTurn), E x ∈ frontier O := fun x hx => on_front V hc P (hin x hx).1 (hin x hx).2
  have hci : ∀ x ∈ Ioo (v s) (v s + fullTurn), ∀ y ∈ Ioo (v s) (v s + fullTurn), cis x = cis y → x = y := fun x hx y hy e => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have h6 := congrArg Complex.im hn
    simp [Complex.mul_im] at h6
    have h7 : x = y + n * fullTurn := by unfold fullTurn; linarith
    have h8 : (-1 : ℝ) < n := by have := hx.1; have := hy.2; by_contra h; nlinarith [not_lt.1 h]
    have h9 : (n : ℝ) < 1 := by have := hx.2; have := hy.1; by_contra h; nlinarith [not_lt.1 h]
    have a1 : (-1 : ℤ) < n := by exact_mod_cast h8
    have a2 : n < (1 : ℤ) := by exact_mod_cast h9
    have : n = 0 := by omega
    rw [h7, this]; simp
  have hcm : ∀ x : ℝ, cpt x ∈ closure disc := fun x => by
    have := N45_1Fin.exp_cl (z := (x : ℂ)) (by simp)
    rw [cis_eq] at this; exact N45_1Fin.pt_mem_cl this
  have hEi : InjOn E (Ioo (v s) (v s + fullTurn)) := fun x hx y hy e => by
    have e1 := (bd_past V hc s x (hin x hx).1).1
    have e2 := (bd_past V hc s y (hin y hy).1).1
    have e3 : d.f s (cpt x) = d.f s (cpt y) := by rw [← e1, ← e2]; exact congrArg (fun z => pt (Complex.exp z)) e
    exact hci x hx y hy (OnePoint.coe_injective (jordan_inj hJ hC (hcm x) (hcm y) e3))
  have hFn : ∀ x ∈ Ioo (v s) (v s + fullTurn), Fn (d.f s) x := fun x hx => by
    show d.f s (pt (Complex.exp (Complex.I * (x : ℂ)))) ≠ pole
    rw [cis_eq]; exact (hin x hx).1
  have hoa : ∀ t > 0, a.u t ∉ Om (win (d.regionAt s)) := fun t ht =>
    past_off V P (frontier_subset_closure (P.pas.fr ▸ Or.inl ⟨t, le_of_lt ht, rfl⟩))
  have hob : ∀ t > 0, b.u t ∉ Om (win (d.regionAt s)) := fun t ht =>
    past_off V P (frontier_subset_closure (P.pas.fr ▸ Or.inr ⟨t, le_of_lt ht, rfl⟩))
  have hnb : ∀ {x l r : ℝ}, x ∈ Ioo l r → ∃ δ > 0, Ioo (x - δ) (x + δ) ⊆ Ioo l r := fun {x l r} hx => by
    refine ⟨min (x - l) (r - x), lt_min (by linarith [hx.1]) (by linarith [hx.2]), fun y hy => ⟨?_, ?_⟩⟩
    · linarith [hy.1, min_le_left (x - l) (r - x)]
    · linarith [hy.2, min_le_right (x - l) (r - x)]
  have sL : Ioo (v s) (w s) ⊆ Ioo (v s) (v s + fullTurn) := Ioo_subset_Ioo_right hwJ.2.le
  have sR : Ioo (w s) (v s + fullTurn) ⊆ Ioo (v s) (v s + fullTurn) := Ioo_subset_Ioo_left hwJ.1.le
  rcases two_arcs P.pas.fa P.pas.fb P.pas.fr a1.cont a2.cont a1.inf a2.inf hwJ hEc hEi hEF ((a1.base 0 le_rfl).trans hu.symm)
    ((a2.base 0 le_rfl).trans hu.symm) with ⟨ρ, ρ', X, Y⟩ | ⟨ρ, ρ', X, Y⟩
  · refine ⟨hwJ, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨δ, hδ, hs⟩ := hnb hx
      have := shore_arm hC (p := p) (T := T) (b := psg a α (-(π / 2) * p.σ)) a1.cont P.pas.fa.inj a1.inf rfl M.sa M.na hoa hδ (ρ := ρ) (X.cont.mono hs)
        (σ := .right) (fun y hy z hz hyz => by
          have := X.anti (hs hy) (hs hz) hyz
          show Side.right.opp.sign * ρ y < Side.right.opp.sign * ρ z
          simp only [Side.opp, Side.sign]; linarith) (fun y hy => X.pos y (hs hy)) (fun y hy => hFn y (sL (hs hy)))
        (fun y hy => (hEl y).trans (X.eq y (hs hy)).symm) (M.la _ (X.pos x hx))
      convert this using 1
      rw [show Side.right.select (0 : ℝ) (2 * π) = 2 * π by simp [Side.select], show Side.right.sign = 1 from rfl]
      show _ = _ + -(π / 2) * p.σ - _ * p.σ
      ring
    · obtain ⟨δ, hδ, hs⟩ := hnb hx
      have := shore_arm hC (p := p) (T := T) (b := psg b β (-(3 * π / 2) * p.σ)) a2.cont P.pas.fb.inj a2.inf rfl M.sb M.nb hob hδ (ρ := ρ') (Y.cont.mono hs)
        (σ := .left) (fun y hy z hz hyz => by
          have := Y.mono (hs hy) (hs hz) hyz
          show Side.left.opp.sign * ρ' y < Side.left.opp.sign * ρ' z
          simp only [Side.opp, Side.sign]; linarith) (fun y hy => Y.pos y (hs hy)) (fun y hy => hFn y (sR (hs hy)))
        (fun y hy => (hEl y).trans (Y.eq y (hs hy)).symm) (M.lb _ (Y.pos x hx))
      convert this using 1
      rw [show Side.left.select (0 : ℝ) (2 * π) = 0 by simp [Side.select], show Side.left.sign = -1 from rfl]
      show _ = _ + -(3 * π / 2) * p.σ - _ * p.σ
      ring
  · exfalso
    obtain ⟨x, hx⟩ : (Ioo (w s) (v s + fullTurn)).Nonempty := nonempty_Ioo.2 hwJ.2
    obtain ⟨δ, hδ, hs⟩ := hnb hx
    obtain ⟨L, S⟩ := side_arm hC (b := psg a α (-(π / 2) * p.σ)) P.pas.fa.inj rfl hδ (ρ := ρ') (Y.cont.mono hs)
      (σ := .left) (fun y hy z hz hyz => by
        have := Y.mono (hs hy) (hs hz) hyz
        show Side.left.opp.sign * ρ' y < Side.left.opp.sign * ρ' z
        simp only [Side.opp, Side.sign]; linarith) (fun y hy => Y.pos y (hs hy)) (fun y hy => hFn y (sR (hs hy)))
      (fun y hy => (hEl y).trans (Y.eq y (hs hy)).symm)
    have hx0 := Y.pos x hx
    have hup : Upp (psg a α (-(π / 2) * p.σ)) O (ρ' x) (Side.left.opp.sign) := by simpa [Side.opp, Side.sign] using M.up _ hx0
    obtain ⟨r, hr, -, hm⟩ := hup.meets (psg_arc a1.cont M.sa hx0 ⟨ρ' x, hx0, P.pas.fa.inj.mono fun y hy => by have := hy.1; show (0 : ℝ) ≤ y; linarith⟩) S
    have hz : ((r / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk r := by
      refine ⟨by show 0 < (_ : ℂ).im; simpa using hr, ?_⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, Complex.norm_real, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]; linarith
    refine past_off V P (subset_closure (hm _ hz)) (lift_mem hC ?_)
    show 0 < (_ : ℂ).im
    simpa using hr

end IGBlueprint.Lib.N46_3Fin.RdX
