import IGBlueprint.Lib.N28_2BankPrefix
import IGBlueprint.Lib.N4_6CommonClock

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Shortening an actual bank piece in its original time corresponds
to cutting its injective raw bank parametrization. -/
theorem bank_piece_cut {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {c : Curve} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hinside : c.run '' Icc a b ⊆ A.neighborhood C)
    (hc : c.Simple) {p : RawCurve}
    (hp : ∀ θ : unitInterval, p θ =
      InverseOn A.f (closure (onSphere C.inside)) (c.run (a+(b-a)*θ)))
    (u : unitInterval) (hu : 0 < u) :
    A.piece C c a (a+(b-a)*u) = Curve.ofRaw (N6_1C.cut.curry (p,u)) := by
  let t := a+(b-a)*(u:ℝ)
  have ht : a<t := by dsimp [t]; nlinarith [mul_pos (sub_pos.mpr hab) (show 0<(u:ℝ) from hu)]
  have htb : t≤b := by dsimp [t]; nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr u.2.2)]
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right htb
  obtain ⟨q,hq,_,hform⟩ := N4_6CommonClock.bank_piece_raw_of_interval hA ha ht
    (htb.trans hb) ((image_mono hsub).trans hinside)
    (hc.mono fun x hx => ⟨ha.trans hx.1,hx.2.trans (htb.trans hb)⟩)
  rw [hq]
  congr 1
  ext θ
  rw [hform]
  change InverseOn A.f (closure (onSphere C.inside))
    (c.run (a+(t-a)*(θ:ℝ))) = p (N6_1C.tmul u θ)
  rw [hp]
  congr 2
  change a+(t-a)*(θ:ℝ) = a+(b-a)*((u:ℝ)*(θ:ℝ))
  dsimp [t]
  ring

/-- Matched outgoing bank pieces can always be shortened strictly
inside two prescribed positive remaining reference times. -/
theorem shorten_bank_match {C : Cap} {A B : BankView} {v w : ℝ} {s r : Side}
    (hA : A.good C v s) (hB : B.good C w r) {c d : Curve}
    (hc : c.Simple) (hd : d.Simple) {a b e f τ σ : ℝ}
    (ha : 0≤a) (hab : a<b) (hb : b≤1) (he : 0≤e) (hef : e<f) (hf : f≤1)
    (hτ : a<τ) (hσ : e<σ)
    (hci : c.run '' Icc a b ⊆ A.neighborhood C)
    (hdi : d.run '' Icc e f ⊆ B.neighborhood C)
    (hm : A.piece C c a b = B.piece C d e f) :
    ∃ t q, a<t ∧ t<b ∧ t<τ ∧ e<q ∧ q<f ∧ q<σ ∧
      c.run '' Icc a t ⊆ A.neighborhood C ∧ d.run '' Icc e q ⊆ B.neighborhood C ∧
      A.piece C c a t=B.piece C d e q ∧ (A.piece C c a t).Nontrivial := by
  obtain ⟨p,hp,hpi,hpf⟩ := N4_6CommonClock.bank_piece_raw_of_interval hA ha hab hb hci
    (hc.mono fun x hx => ⟨ha.trans hx.1,hx.2.trans hb⟩)
  obtain ⟨z,hz,hzi,hzf⟩ := N4_6CommonClock.bank_piece_raw_of_interval hB he hef hf hdi
    (hd.mono fun x hx => ⟨he.trans hx.1,hx.2.trans hf⟩)
  let x : unitInterval := ⟨(min b τ-a)/(b-a),⟨
    div_nonneg (sub_nonneg.mpr (le_min hab.le hτ.le)) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).2 (sub_le_sub_right (min_le_left b τ) _)⟩⟩
  let y : unitInterval := ⟨(min f σ-e)/(f-e),⟨
    div_nonneg (sub_nonneg.mpr (le_min hef.le hσ.le)) (sub_nonneg.mpr hef.le),
    (div_le_one (sub_pos.mpr hef)).2 (sub_le_sub_right (min_le_left f σ) _)⟩⟩
  have hx : 0<x := div_pos (sub_pos.mpr (lt_min hab hτ)) (sub_pos.mpr hab)
  have hy : 0<y := div_pos (sub_pos.mpr (lt_min hef hσ)) (sub_pos.mpr hef)
  obtain ⟨u,v,hu,hux,hv,hvy,hcut⟩ := common_short_raw_prefix
    (fun h => hx.ne' (hpi h)) (fun h => hy.ne' (hzi h)) (hp.symm.trans (hm.trans hz))
  let t := a+(b-a)*(u:ℝ)
  let q := e+(f-e)*(v:ℝ)
  have htx : t<min b τ := by
    have hh : (u:ℝ)<(min b τ-a)/(b-a) := hux
    have hh' := (lt_div_iff₀ (sub_pos.mpr hab)).1 hh
    dsimp [t]
    linarith
  have hqy : q<min f σ := by
    have hh : (v:ℝ)<(min f σ-e)/(f-e) := hvy
    have hh' := (lt_div_iff₀ (sub_pos.mpr hef)).1 hh
    dsimp [q]
    linarith
  refine ⟨t,q,?_,htx.trans_le (min_le_left _ _),htx.trans_le (min_le_right _ _),
    ?_,hqy.trans_le (min_le_left _ _),hqy.trans_le (min_le_right _ _),?_,?_,?_,?_⟩
  · dsimp [t]; linarith [mul_pos (sub_pos.mpr hab) (show 0<(u:ℝ) from hu)]
  · dsimp [q]; linarith [mul_pos (sub_pos.mpr hef) (show 0<(v:ℝ) from hv)]
  · exact (image_mono (Icc_subset_Icc_right (htx.trans_le (min_le_left _ _)).le)).trans hci
  · exact (image_mono (Icc_subset_Icc_right (hqy.trans_le (min_le_left _ _)).le)).trans hdi
  · exact (bank_piece_cut hA ha hab hb hci hc hpf u hu).trans
      (hcut.trans (bank_piece_cut hB he hef hf hdi hd hzf v hv).symm)

  · have hat : a<t := by dsimp [t]; linarith [mul_pos (sub_pos.mpr hab) (show 0<(u:ℝ) from hu)]
    have htb : t≤b := (htx.trans_le (min_le_left _ _)).le
    obtain ⟨r,hr,hri,_⟩ := N4_6CommonClock.bank_piece_raw_of_interval hA ha hat (htb.trans hb)
      ((image_mono (Icc_subset_Icc_right htb)).trans hci)
      (hc.mono fun x hx => ⟨ha.trans hx.1,hx.2.trans (htb.trans hb)⟩)
    rw [hr,Curve.Nontrivial,N4_1.trace_ofRaw]
    exact ⟨r 0,mem_range_self 0,r 1,mem_range_self 1,fun h => zero_ne_one (hri h)⟩

end IGBlueprint.Lib.N28_2
