# Verification record

The certificate concerns a fixed ordered formula, distinct satisfying assignment–mask pairs and exactly s revealed variables. The reference count includes all assignments. Natural subtraction truncates at zero. The two inequalities correspond to compress_count and compress_geometric. The last choice of parameters is short_count. Neither a joint tail estimate nor a general complexity lower bound is asserted.

Lean 4.19.0 with Std. The checker rebuilds the proof in a fresh directory and checks each declaration and its dependencies.

```
a003522fa2edbd4ae7e21e3a289b0bcdcb6b6f5d17911a280ade5a0341008517  paper.md
37b30d160de407d6f4604a2c12227b6642864efb9628f1223b2be4a7b724f22f  Main.lean
#print axioms ProjectionDecode.encode_injective
#print axioms ProjectionDecode.compress_injective
#print axioms ProjectionDecode.compress_length
#print axioms ProjectionDecode.image_nodup
#print axioms ProjectionDecode.compress_count
#print axioms ProjectionDecode.geometric
#print axioms ProjectionDecode.compress_geometric
#print axioms ProjectionDecode.short_count
```
