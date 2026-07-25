# Standalone build. Does not use the root td-theory Makefile: this development
# must compile on its own, independent of the files in the main tree that do
# not build.

ROCQ  ?= coqc
FLAGS := -Q . Cascade

VFILES  := Tower.v Cascade.v Observable.v Example.v
VOFILES := $(VFILES:.v=.vo)

.PHONY: all audit clean

all: $(VOFILES)

Tower.vo: Tower.v
	$(ROCQ) $(FLAGS) $<

Cascade.vo: Cascade.v Tower.vo
	$(ROCQ) $(FLAGS) $<

Observable.vo: Observable.v Tower.vo Cascade.vo
	$(ROCQ) $(FLAGS) $<

Example.vo: Example.v Tower.vo Cascade.vo Observable.vo
	$(ROCQ) $(FLAGS) $<

# 21 headline results, every one of which must be closed under the global
# context. Fails the build if an axiom or Admitted enters.
EXPECTED_CLOSED := 21

audit: $(VOFILES)
	@$(ROCQ) $(FLAGS) Audit.v > audit.out 2>&1 || (cat audit.out; exit 1)
	@closed=$$(grep -c '^Closed under the global context$$' audit.out); \
	 axioms=$$(grep -c '^Axioms:' audit.out); \
	 adm=$$(grep -ci 'admitted' audit.out); \
	 echo "closed=$$closed (expected $(EXPECTED_CLOSED))  axioms=$$axioms  admitted=$$adm"; \
	 if [ "$$closed" -eq $(EXPECTED_CLOSED) ] && [ "$$axioms" -eq 0 ] \
	    && [ "$$adm" -eq 0 ]; then \
	   echo "AUDIT PASS"; \
	 else \
	   echo "AUDIT FAIL - assumption profile changed; see audit.out"; exit 1; \
	 fi

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux audit.out
