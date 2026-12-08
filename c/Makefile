CC      ?= cc
AR      ?= ar

UNAME_S := $(shell uname -s)
UNAME_M := $(shell uname -m)

ifeq ($(UNAME_S),Darwin)
  ifeq ($(UNAME_M),arm64)
    ARCH_FLAGS ?= -mcpu=native
  else
    ARCH_FLAGS ?= -march=native
  endif
else
  ARCH_FLAGS ?= -march=native
endif

CFLAGS   := -std=c11 -Wall -Wextra -Werror -O3 $(ARCH_FLAGS) -Iinclude
OSSL_CFLAGS := $(shell pkg-config --cflags libcrypto 2>/dev/null)
OSSL_LIBS   := $(shell pkg-config --libs libcrypto 2>/dev/null)
ifeq ($(strip $(OSSL_LIBS)),)
  OSSL_CFLAGS := -I/opt/homebrew/opt/openssl/include
  OSSL_LIBS   := -L/opt/homebrew/opt/openssl/lib -lcrypto
endif

LIB_SRCS := src/keccak.c src/gf2x.c src/code_rm_rs.c src/pihqc.c
LIB_OBJS := $(LIB_SRCS:.c=.o)

.PHONY: all test test-pihqc test-pivault test-asan test-portable clean

all: libpihqc.a test_pihqc pi-vault

src/%.o: src/%.c include/pihqc.h include/pihqc_internal.h
	$(CC) $(CFLAGS) -Wframe-larger-than=4096 -c $< -o $@

libpihqc.a: $(LIB_OBJS)
	$(AR) rcs $@ $^

test_pihqc: tests/test_pihqc.c libpihqc.a
	$(CC) $(CFLAGS) tests/test_pihqc.c libpihqc.a -pthread -o $@

pi-vault: src/pivault.c libpihqc.a
	$(CC) $(CFLAGS) $(OSSL_CFLAGS) src/pivault.c libpihqc.a $(OSSL_LIBS) -o $@

test: test-pihqc test-pivault

test-pihqc: test_pihqc
	./test_pihqc

test-pivault: pi-vault
	bash tests/test_pivault.sh

test-asan:
	$(CC) -std=c11 -Wall -Wextra -Werror -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Iinclude $(LIB_SRCS) tests/test_pihqc.c -pthread -o test_pihqc_asan
	./test_pihqc_asan
	$(CC) -std=c11 -Wall -Wextra -Werror -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Iinclude $(OSSL_CFLAGS) $(LIB_SRCS) src/pivault.c $(OSSL_LIBS) -o pi-vault-asan
	PIVAULT_BIN=./pi-vault-asan bash tests/test_pivault.sh
	rm -rf test_pihqc_asan pi-vault-asan test_pihqc_asan.dSYM pi-vault-asan.dSYM

test-portable:
	$(CC) -std=c11 -Wall -Wextra -Werror -O3 -DPIHQC_FORCE_PORTABLE_GF2X -Iinclude $(LIB_SRCS) tests/test_pihqc.c -pthread -o test_pihqc_portable
	./test_pihqc_portable
	rm -f test_pihqc_portable

clean:
	rm -rf $(LIB_OBJS) libpihqc.a test_pihqc pi-vault test_pihqc_asan pi-vault-asan test_pihqc_portable *.dSYM
